"""Planes on Hermitian fourfolds: explicit lattices of algebraic classes on the supersingular Fermat fourfolds of degree
q+1 over F_{q^2}, q = 2, 3, 4 (AHM IV, section on Hermitian fourfolds).

  python -B hermitian_planes.py [q ...]      (default: 2 3 4)

The Fermat hypersurface X_q: x_0^{q+1} + ... + x_5^{q+1} = 0 in P^5 over F_{q^2} is the Hermitian fourfold of the form
H(x, y) = sum x_i y_i^q; its planes defined over F_{q^2} are the projectivised totally isotropic subspaces of dimension 3
of F_{q^2}^6; there are (q+1)(q^3+1)(q^5+1) of them.  Intersection numbers of planes on the smooth fourfold X_q of degree
d = q + 1 (index 6 - d):
    P.P   = c_2(N_{P/X}) = d^2 - 3d + 3          (self-intersection formula)
    P.P'  = 2 - d     if P and P' meet along a line   (excess intersection, clean, E of degree (6-d) - 3 - 3 + 2)
    P.P'  = 1         if they meet in one point        (transversal)
    P.P'  = 0         if they are disjoint
and h^2.P = 1, h^2.h^2 = d.  Self-test: for d = 3, three planes P1, P2, P3 in a P^3 with P1 + P2 + P3 = h^2 give
P1.(P1+P2+P3) = 3 - 1 - 1 = 1 = h^2.P1.

For each q the script enumerates (q = 2) or samples (q = 3, 4) planes, computes the Gram matrix of their classes,
its rank (expected b_4 = 23, 184, 821 if the planes span H^4), whether the form is positive definite on their span
(Theorems B, C and D of AHM IV predict it), and, when feasible, the determinant of the lattice they span.
"""
import random
import sys
from fractions import Fraction

import numpy as np


# ---------------------------------------------------------------------------------------------------------------
# finite fields F_{q^2} as tables
def make_field(q):
    if q == 2:
        p, n, mod = 2, 2, [1, 1, 1]          # x^2 + x + 1
    elif q == 3:
        p, n, mod = 3, 2, [1, 0, 1]          # x^2 + 1
    elif q == 4:
        p, n, mod = 2, 4, [1, 1, 0, 0, 1]    # x^4 + x + 1  (low degree first)
    else:
        raise ValueError(q)
    Q = p ** n

    def to_vec(a):
        v = []
        for _ in range(n):
            v.append(a % p)
            a //= p
        return v

    def to_int(v):
        a = 0
        for c in reversed(v):
            a = a * p + c
        return a

    add = [[to_int([(x + y) % p for x, y in zip(to_vec(a), to_vec(b))]) for b in range(Q)] for a in range(Q)]
    neg = [to_int([(-x) % p for x in to_vec(a)]) for a in range(Q)]

    def polymul(u, v):
        r = [0] * (2 * n - 1)
        for i, x in enumerate(u):
            for j, y in enumerate(v):
                r[i + j] = (r[i + j] + x * y) % p
        for k in range(2 * n - 2, n - 1, -1):     # reduce by the monic modulus
            c = r[k]
            if c:
                for t in range(n + 1):
                    r[k - n + t] = (r[k - n + t] - c * mod[t]) % p
        return r[:n]

    mul = [[to_int(polymul(to_vec(a), to_vec(b))) for b in range(Q)] for a in range(Q)]
    inv = [0] * Q
    for a in range(1, Q):
        for b in range(1, Q):
            if mul[a][b] == 1:
                inv[a] = b
    frob = [a for a in range(Q)]
    for a in range(Q):
        x = 1
        for _ in range(q):
            x = mul[x][a]
        frob[a] = x
    # sanity: frob is an involution of F_{q^2} fixing exactly q elements
    assert all(frob[frob[a]] == a for a in range(Q)) and sum(1 for a in range(Q) if frob[a] == a) == q
    return Q, add, neg, mul, inv, frob


class Geometry:
    def __init__(self, q):
        self.q = q
        self.Q, self.add, self.neg, self.mul, self.inv, self.frob = make_field(q)

    def herm(self, x, y):
        s = 0
        for a, b in zip(x, y):
            s = self.add[s][self.mul[a][self.frob[b]]]
        return s

    def normalize(self, v):
        for c in v:
            if c:
                ic = self.inv[c]
                return tuple(self.mul[ic][x] for x in v)
        return None

    def rref(self, rows):
        """Reduced row echelon form of a list of vectors; returns the tuple of nonzero rows."""
        M = [list(r) for r in rows]
        piv_row = 0
        ncol = len(M[0])
        for col in range(ncol):
            pr = None
            for r in range(piv_row, len(M)):
                if M[r][col]:
                    pr = r
                    break
            if pr is None:
                continue
            M[piv_row], M[pr] = M[pr], M[piv_row]
            ic = self.inv[M[piv_row][col]]
            M[piv_row] = [self.mul[ic][x] for x in M[piv_row]]
            for r in range(len(M)):
                if r != piv_row and M[r][col]:
                    c = M[r][col]
                    M[r] = [self.add[x][self.neg[self.mul[c][y]]] for x, y in zip(M[r], M[piv_row])]
            piv_row += 1
        return tuple(tuple(r) for r in M[:piv_row])

    def span_points(self, basis):
        """All normalised nonzero vectors of the span of a basis (as a frozenset of tuples)."""
        pts = set()
        k = len(basis)
        Q = self.Q
        for coeffs in np.ndindex(*([Q] * k)):
            if not any(coeffs):
                continue
            v = [0] * 6
            for c, b in zip(coeffs, basis):
                if c:
                    v = [self.add[x][self.mul[c][y]] for x, y in zip(v, b)]
            pts.add(self.normalize(v))
        return frozenset(pts)

    def isotropic_points(self):
        """Normalised isotropic vectors: first nonzero coordinate 1."""
        Q = self.Q
        norm = [self.mul[a][self.frob[a]] for a in range(Q)]
        pts = []
        for lead in range(6):
            for rest in np.ndindex(*([Q] * (5 - lead))):
                s = 1
                for c in rest:
                    s = self.add[s][norm[c]]
                if s == 0:
                    pts.append(tuple([0] * lead + [1] + [int(c) for c in rest]))
        return pts

    def random_plane(self, pts, rng):
        """A random totally isotropic 3-space: v, then w in v^perp, then u in <v,w>^perp, all isotropic."""
        while True:
            v = rng.choice(pts)
            cand = [w for w in rng.sample(pts, min(len(pts), 4000)) if self.herm(v, w) == 0 and self.rref([v, w]).__len__() == 2]
            if not cand:
                continue
            w = rng.choice(cand)
            cand2 = [u for u in rng.sample(pts, min(len(pts), 8000))
                     if self.herm(v, u) == 0 and self.herm(w, u) == 0 and len(self.rref([v, w, u])) == 3]
            if not cand2:
                continue
            u = rng.choice(cand2)
            return self.rref([v, w, u])

    def all_planes(self, pts):
        planes = set()
        ptset = pts
        for v in ptset:
            perp = [w for w in ptset if self.herm(v, w) == 0 and w != v]
            for w in perp:
                if len(self.rref([v, w])) < 2:
                    continue
                for u in perp:
                    if self.herm(w, u) == 0 and len(self.rref([v, w, u])) == 3:
                        planes.add(self.rref([v, w, u]))
            if len(planes) >= (self.q + 1) * (self.q ** 3 + 1) * (self.q ** 5 + 1):
                break
        return sorted(planes)


def gram_of(planes, geo, d):
    idx = {}
    masks = []
    for P in planes:
        m = 0
        for pt in geo.span_points(P):
            if pt not in idx:
                idx[pt] = len(idx)
            m |= 1 << idx[pt]
        masks.append(m)
    n = len(planes)
    line_size = geo.q ** 2 + 1
    G = np.zeros((n, n), dtype=np.int64)
    self_int = d * d - 3 * d + 3
    for i in range(n):
        G[i, i] = self_int
        for j in range(i + 1, n):
            c = bin(masks[i] & masks[j]).count("1")
            if c == 0:
                v = 0
            elif c == 1:
                v = 1
            elif c == line_size:
                v = 2 - d
            else:
                raise AssertionError("unexpected intersection of %d points" % c)
            G[i, j] = G[j, i] = v
    return G


def _elim_mod(G, p=32749, stop=None):
    """Row-reduce G modulo p with numpy; returns the indices of pivot rows (a maximal independent set of rows)."""
    A = (np.array(G, dtype=np.int64) % p)
    n, m = A.shape
    rows = list(range(n))
    pivots = []
    r = 0
    for c in range(m):
        if r == n:
            break
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0:
            continue
        k = r + nz[0]
        if k != r:
            A[[r, k]] = A[[k, r]]
            rows[r], rows[k] = rows[k], rows[r]
        iv = pow(int(A[r, c]), p - 2, p)
        A[r] = (A[r] * iv) % p
        col = A[:, c].copy()
        col[r] = 0
        nzr = np.nonzero(col)[0]
        if len(nzr):
            A[nzr] = (A[nzr] - np.outer(col[nzr], A[r])) % p
        pivots.append(rows[r])
        r += 1
        if stop and r == stop:
            break
    return pivots


def rank_mod(G):
    return len(_elim_mod(G))


def independent_subset(G, r):
    return sorted(_elim_mod(G.T, stop=r)) if False else sorted(_elim_mod(G, stop=r))


def exact_det(M):
    """Determinant of an integer matrix by fraction-free Bareiss elimination."""
    A = [list(map(int, row)) for row in M]
    n = len(A)
    sign, prev = 1, 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if A[i][k]), None)
            if sw is None:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def ldl_pivots(M):
    """Pivots of the LDL decomposition of a symmetric integer matrix, in exact rational arithmetic."""
    A = [[Fraction(int(x)) for x in row] for row in M]
    n = len(A)
    piv = []
    for k in range(n):
        d = A[k][k]
        piv.append(d)
        if d == 0:
            break
        rowk = A[k]
        for i in range(k + 1, n):
            f = A[i][k] / d
            if f:
                Ai = A[i]
                for j in range(k + 1, n):
                    Ai[j] -= f * rowk[j]
    return piv


def factor_small(n):
    n = int(n)
    f = []
    d = 2
    while d * d <= n and d < 10 ** 6:
        e = 0
        while n % d == 0:
            n //= d
            e += 1
        if e:
            f.append("%d^%d" % (d, e))
        d += 1
    if n > 1:
        f.append(str(n))
    return " * ".join(f) or "1"


def snf_valuations(G, ell, K):
    """Valuations at ell of the invariant factors of the integer matrix G, by elimination over Z/ell^K."""
    M = ell ** K
    A = np.array(G, dtype=object) % M
    n, m = A.shape
    vals = []
    r0 = 0
    while r0 < min(n, m):
        sub = A[r0:, r0:]
        best = None
        for (i, j), x in np.ndenumerate(sub):
            if x % M:
                v = 0
                y = int(x)
                while y % ell == 0:
                    y //= ell
                    v += 1
                if best is None or v < best[0]:
                    best = (v, i + r0, j + r0)
                    if v == 0:
                        break
        if best is None:
            break
        v, i, j = best
        A[[r0, i]] = A[[i, r0]]
        A[:, [r0, j]] = A[:, [j, r0]]
        piv = int(A[r0, r0])
        u = piv // ell ** v
        uinv = pow(u, -1, M)
        for i2 in range(r0 + 1, n):
            if A[i2, r0] % M:
                f = (int(A[i2, r0]) // ell ** v) * uinv % M
                A[i2, r0:] = (A[i2, r0:] - f * A[r0, r0:]) % M
        for j2 in range(r0 + 1, m):
            A[r0, j2] = 0
        vals.append(v)
        r0 += 1
    return vals


def lattice_det_snf(G, r, rng):
    """det of the lattice spanned by vectors with Gram matrix G: the product of the nonzero invariant factors of G."""
    dets = []
    for _ in range(3):
        idx = list(range(G.shape[0]))
        rng.shuffle(idx)
        sub = sorted(_elim_mod(G[idx][:, :], stop=r))
        sub = [idx[i] for i in sub]
        dets.append(abs(exact_det(G[np.ix_(sub, sub)])))
    from math import gcd
    g = 0
    for d in dets:
        g = gcd(g, d)
    primes = []
    n = g
    d = 2
    while d * d <= n and d < 10 ** 5:
        if n % d == 0:
            primes.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        primes.append(n)
    D = 1
    for ell in primes:
        K = 1
        while ell ** K <= g:
            K += 1
        vals = snf_valuations(G, ell, K + 1)
        if len(vals) != r:
            raise AssertionError("precision too low for ell = %d" % ell)
        D *= ell ** sum(vals)
    return D


def lattice_det(G, sub):
    """Determinant of the lattice spanned by all the vectors whose Gram matrix is G, given an independent subset."""
    Gs = G[np.ix_(sub, sub)]
    det_sub = exact_det(Gs)
    # coordinates of every vector in the basis 'sub': C = Gs^{-1} G[sub, :], rational with denominator dividing det_sub
    import sympy
    Gs_s = sympy.Matrix(Gs.tolist())
    C = Gs_s.inv() * sympy.Matrix(G[sub, :].tolist())
    den = sympy.ilcm(*[sympy.fraction(x)[1] for x in C])
    Ci = (C * den).applyfunc(lambda x: int(x))
    # Hermite normal form of the integer coordinate lattice (columns generate the lattice)
    from sympy.matrices.normalforms import hermite_normal_form
    H = hermite_normal_form(Ci)
    B = H[:, :len(sub)]
    detB = abs(B.det())
    r = len(sub)
    return Fraction(int(det_sub)) * Fraction(int(detB), int(den) ** r) ** 2


def run(q, rng):
    d = q + 1
    geo = Geometry(q)
    pts = geo.isotropic_points()
    exp_pts = (q ** 6 - 1) * (q ** 5 + 1) // (q ** 2 - 1)
    exp_planes = (q + 1) * (q ** 3 + 1) * (q ** 5 + 1)
    b4 = {2: 23, 3: 184, 4: 821}[q]
    print("q = %d : Fermat hypersurface of degree %d over F_%d ; isotropic points %d (expected %d) ; planes in all %d"
          % (q, d, q * q, len(pts), exp_pts, exp_planes))
    assert len(pts) == exp_pts
    if q == 2:
        planes = geo.all_planes(pts)
        print("   all planes enumerated: %d" % len(planes))
        assert len(planes) == exp_planes
    else:
        import os
        target = int(os.environ.get('PLANES_%d' % q, {3: 700, 4: 2400}[q]))
        planes = set()
        while len(planes) < target:
            planes.add(geo.random_plane(pts, rng))
        planes = sorted(planes)
        print("   random planes sampled: %d" % len(planes))
    G = gram_of(planes, geo, d)
    r = rank_mod(G)
    ev = np.linalg.eigvalsh(G.astype(float))
    pos = ev[ev > 1e-6]
    neg = ev[ev < -1e-6]
    print("   rank of the Gram matrix: %d (b_4 = %d) ; positive eigenvalues %d, negative %d, smallest positive %.4f"
          % (r, b4, len(pos), len(neg), pos.min() if len(pos) else float("nan")))
    out = {"q": q, "rank": r, "neg": len(neg)}
    sub = independent_subset(G, r)
    Gs = G[np.ix_(sub, sub)].astype(float)
    lam = np.linalg.eigvalsh(Gs)
    nrm = float(np.abs(G[np.ix_(sub, sub)]).sum(axis=1).max())      # >= spectral norm of Gs
    delta = 10 * len(sub) * np.finfo(float).eps * nrm                # backward error bound of the symmetric eigensolver
    print("   Gram matrix of %d planes independent modulo 32749: smallest eigenvalue %.6f, error bound %.2e : %s"
          % (len(sub), lam.min(), delta, "positive definite" if lam.min() > delta else "NOT certified"))
    out["neg"] += 0 if lam.min() > delta else 1
    if r <= 200:
        Gs = G[np.ix_(sub, sub)]
        piv = ldl_pivots(Gs)
        print("   exact LDL of the Gram matrix of %d independent planes: all %d pivots positive: %s ; smallest pivot %s"
              % (r, len(piv), all(x > 0 for x in piv), min(piv)))
        out["neg"] += sum(1 for x in piv if x <= 0)
    if r <= 200:
        D = lattice_det_snf(G, r, rng)
        out["det"] = D
        print("   determinant of the lattice spanned by the planes: %s = %s" % (D, factor_small(D)))
    return out


def main():
    qs = [int(a) for a in sys.argv[1:]] or [2, 3, 4]
    rng = random.Random(20261202)
    ok = True
    # self-test of the intersection numbers for d = 3
    ok &= (3 * 3 - 3 * 3 + 3) + 2 * (2 - 3) == 1
    for q in qs:
        res = run(q, rng)
        ok &= res["neg"] == 0
        print()
    print("HERMITIAN PLANES:", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
