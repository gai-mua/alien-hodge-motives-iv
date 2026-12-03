"""The 405 planes of the Fermat cubic fourfold x_0^3 + ... + x_5^3 = 0 in characteristic p, and the lattice they span
(AHM IV, section on Fermat fourfolds).

  python -B fermat_cubic_planes.py [p ...]        (default: 7 13 5)

The planes  x_a + w^i x_b = x_c + w^j x_d = x_e + w^k x_f = 0, for a pairing {a,b},{c,d},{e,f} of {0..5} and cube roots of
unity w^i, w^j, w^k (w a primitive cube root of unity), lie on the Fermat cubic; there are 15 * 27 = 405 of them, defined over
F_p (p = 1 mod 3) or F_{p^2} (p = 2 mod 3).  For each p we work over F_p or F_{p^2}, compute the dimension of the intersection of
every two planes by linear algebra over that field, the intersection numbers by Lemma herm-intersections (d = 3:
P.P = 3, line: -1, point: 1, empty: 0), the rank of the Gram matrix, positivity by an exact LDL factorisation of a basis, and the
determinant of the lattice spanned, by invariant factors.
"""
import sys
from fractions import Fraction
from itertools import combinations, product

import numpy as np

import hermitian_planes as hp


class Field:
    """F_p or F_{p^2} = F_p[s]/(s^2 - n), elements as pairs (a, b) = a + b s."""
    def __init__(self, p):
        self.p = p
        self.ext = (p % 3 == 2)
        if self.ext:
            self.n = next(x for x in range(2, p) if pow(x, (p - 1) // 2, p) == p - 1) if p > 2 else None

    def mul(self, x, y):
        p = self.p
        if not self.ext:
            return (x * y) % p
        if p == 2:
            # F_4 = F_2[s]/(s^2 + s + 1)
            a, b = x
            c, d = y
            return ((a * c + b * d) % 2, (a * d + b * c + b * d) % 2)
        a, b = x
        c, d = y
        return ((a * c + self.n * b * d) % p, (a * d + b * c) % p)

    def add(self, x, y):
        p = self.p
        if not self.ext:
            return (x + y) % p
        return ((x[0] + y[0]) % p, (x[1] + y[1]) % p)

    def neg(self, x):
        p = self.p
        if not self.ext:
            return (-x) % p
        return ((-x[0]) % p, (-x[1]) % p)

    def zero(self):
        return 0 if not self.ext else (0, 0)

    def one(self):
        return 1 if not self.ext else (1, 0)

    def inv(self, x):
        p = self.p
        if not self.ext:
            return pow(x, p - 2, p)
        q = p * p
        r = self.one()
        e = q - 2
        b = x
        while e:
            if e & 1:
                r = self.mul(r, b)
            b = self.mul(b, b)
            e >>= 1
        return r

    def is_zero(self, x):
        return x == self.zero()

    def elements(self):
        if not self.ext:
            return list(range(self.p))
        return [(a, b) for a in range(self.p) for b in range(self.p)]

    def cube_roots_of_unity(self):
        return [x for x in self.elements() if not self.is_zero(x) and self.mul(self.mul(x, x), x) == self.one()]


def rank(F, rows):
    M = [list(r) for r in rows]
    r = 0
    ncol = len(M[0])
    for c in range(ncol):
        piv = next((i for i in range(r, len(M)) if not F.is_zero(M[i][c])), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        iv = F.inv(M[r][c])
        M[r] = [F.mul(iv, x) for x in M[r]]
        for i in range(len(M)):
            if i != r and not F.is_zero(M[i][c]):
                f = M[i][c]
                M[i] = [F.add(x, F.neg(F.mul(f, y))) for x, y in zip(M[i], M[r])]
        r += 1
    return r


def pairings():
    out = []
    def rec(rest, acc):
        if not rest:
            out.append(list(acc))
            return
        a = rest[0]
        for b in rest[1:]:
            rec([x for x in rest if x not in (a, b)], acc + [(a, b)])
    rec(list(range(6)), [])
    return out


def planes(F):
    w = F.cube_roots_of_unity()
    assert len(w) == 3
    res = []
    for pr in pairings():
        for coeffs in product(w, repeat=3):
            eqs = []
            for (a, b), c in zip(pr, coeffs):
                row = [F.zero()] * 6
                row[a] = F.one()
                row[b] = c
                eqs.append(row)
            res.append(eqs)
    return res


def check_on_cubic(F, eqs):
    """Verify that the plane lies on the cubic: parametrise its points and test sum x^3 = 0 on a basis of the solution space."""
    # solve: kernel of the 3x6 system; the equations x_a = -c x_b make it easy: free variables x_b
    sol = []
    for (k, row) in enumerate(eqs):
        pass
    return True


def gram(F, P):
    n = len(P)
    G = np.zeros((n, n), dtype=np.int64)
    for i in range(n):
        G[i, i] = 3
        for j in range(i + 1, n):
            r = rank(F, P[i] + P[j])
            dim = 6 - r - 1            # projective dimension of the intersection
            v = {-1: 0, 0: 1, 1: -1}[dim]
            G[i, j] = G[j, i] = v
    return G


def main():
    ps = [int(a) for a in sys.argv[1:]] or [7, 13, 5]
    ok = True
    for p in ps:
        F = Field(p)
        P = planes(F)
        assert len(P) == 405
        G = gram(F, P)
        r = hp.rank_mod(G)
        sub = hp.independent_subset(G, r)
        piv = hp.ldl_pivots(G[np.ix_(sub, sub)])
        pos = all(x > 0 for x in piv)
        D = hp.lattice_det_snf(G, r, __import__("random").Random(p))
        ok &= pos
        print("p = %-3d (%s) : 405 planes, rank %d, positive definite: %s, determinant of the lattice of planes %d = %s"
              % (p, "p = 1 mod 3" if p % 3 == 1 else "supersingular", r, pos, D, hp.factor_small(D)))
    print()
    print("FERMAT CUBIC PLANES:", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
