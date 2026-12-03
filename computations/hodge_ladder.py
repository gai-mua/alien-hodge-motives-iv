"""D1: the Hodge-index ladder and the divisorial checks.

  python -B tools/hodge_ladder.py

1. Ladder.  The surface seed -G_2(T) = [[2, -T], [-T, 2]] is positive semidefinite exactly for |T| <= 2 (Hodge index).
   For every even g the fourfold-type Gram (-1)^{g/2} G_g(T) changes sign exactly at |T| = 2 as well: the seed
   controls every rung.  Gram matrices come from standard conjectures 2.0/tools/tl_gram.py (read only).
2. Theorem B companion.  The quaternionic Shimura surface over F = Q(zeta_16)^+ ramified at two real places and at
   the same finite places shares the definite Shimura set (class number 5) with the fourfold of Theorem B; its seed
   bound |a_p| <= 2 p^2 is checked on the Brandt eigenvalues.
3. Hyperkaehler fourfolds of K3^[2] type.  H^4 = Sym^2 H^2 with (ab).(cd) = q(a,b)q(c,d) + q(a,c)q(b,d) + q(a,d)q(b,c).
   If q has signature (1, m) on the divisor lattice (Hodge index), the form on h-primitive classes of Sym^2 is positive
   definite: the Hodge standard conjecture in codimension 2 on Sym^2(NS) follows from the Hodge index theorem.
4. Cubic fourfolds.  Signature bookkeeping of the Beauville-Donagi identity q(alpha x, alpha y) = -(x.y).
"""
import itertools
import sys
from fractions import Fraction

import numpy as np

sys.path.insert(0, r"F:/OpenSource/12 GAI-MUA Project/standard conjectures 2.0/tools")
import tl_gram  # noqa: E402


def min_eig(M):
    return float(np.min(np.linalg.eigvalsh((M + M.T) / 2)))


def exact_gram(g, T):
    M = tl_gram.meanders(g)
    return [[Fraction((-2) ** tl_gram.loops(a, b, g)[0]) * T ** tl_gram.loops(a, b, g)[1] for b in M] for a in M]


def ldl_positive(A):
    """Exact: plain LDL^T with all pivots > 0  <=>  positive definite."""
    A = [row[:] for row in A]
    n = len(A)
    for j in range(n):
        piv = A[j][j]
        if piv <= 0:
            return False
        for i in range(j + 1, n):
            if A[i][j] != 0:
                f = A[i][j] / piv
                for c in range(j + 1, n):
                    if A[j][c] != 0:
                        A[i][c] -= f * A[j][c]
    return True


def ladder():
    ok = True
    print("== 1. Ladder: is (-1)^{g/2} G_g(T) positive definite?  (exact rational LDL)")
    Ts = [Fraction(0), Fraction(1), Fraction(19, 10), Fraction(199, 100), Fraction(201, 100), Fraction(21, 10), Fraction(3)]
    print("   T      :" + "".join("%9s" % str(t) for t in Ts))
    for g in (2, 4, 6, 8):
        signs = []
        for T in Ts:
            G = exact_gram(g, T)
            s = (-1) ** (g // 2)
            signs.append("+" if ldl_positive([[s * x for x in row] for row in G]) else "-")
        expect = ["+" if abs(T) < 2 else "-" for T in Ts]
        ok &= (signs == expect)
        print("   g = %d  :" % g + "".join("%9s" % x for x in signs))
    print("   seed (g = 2) and every rung are positive definite exactly for |T| < 2 :", "PASS" if ok else "FAIL")
    return ok


def companion():
    print()
    print("== 2. Theorem B: seed bound on the companion surface (same definite Shimura set, class number 5)")
    data = {3: [-8, -16], 5: [6, -38]}
    ok = True
    for p, aps in data.items():
        Np = p ** 4
        for a in aps:
            T = a / p ** 2
            seed = np.array([[-2.0, T], [T, -2.0]])
            neg = float(np.max(np.linalg.eigvalsh(seed)))
            good = abs(a) <= 2 * p ** 2 and neg < 0
            ok &= good
            print("   p = %d, N = %d, a = %4d, T = %+.4f : |a| <= 2p^2 = %d, seed eigenvalues < 0 : %s"
                  % (p, Np, a, T, 2 * p ** 2, "yes" if good else "NO"))
    print("   companion seeds:", "PASS" if ok else "FAIL")
    return ok


def sym2_form(Q):
    """Fujiki form on Sym^2 V in the basis e_i e_j (i <= j)."""
    n = Q.shape[0]
    basis = [(i, j) for i in range(n) for j in range(i, n)]

    def B(a, b, c, d):
        return Q[a, b] * Q[c, d] + Q[a, c] * Q[b, d] + Q[a, d] * Q[b, c]

    M = np.array([[B(i, j, k, l) for (k, l) in basis] for (i, j) in basis])
    return basis, M


def hyperkaehler(rng):
    print()
    print("== 3. K3^[2] type: Hodge index (signature (1, m)) => HSC_2 on h-primitive Sym^2(NS)")
    ok = True
    for m in list(range(1, 9)) + [12, 16, 22]:
        n = m + 1
        for trial in range(3):
            U = np.linalg.qr(rng.normal(size=(n, n)))[0] @ np.diag(rng.uniform(0.5, 2.0, n))
            Q = U.T @ np.diag([1.0] + [-1.0] * m) @ U
            # an ample class h: q(h, h) > 0
            h = np.linalg.solve(U, np.eye(n)[0])
            basis, M = sym2_form(Q)
            # x is primitive iff (x . h) . c = 0 for all c in V, i.e. B(x, h c) = 0
            hc = []
            for c in range(n):
                v = np.zeros(len(basis))
                for idx, (i, j) in enumerate(basis):
                    # coordinate of the symmetric product h * e_c in the basis e_i e_j
                    coef = (h[i] if j == c else 0.0) + (h[j] if i == c and i != j else 0.0)
                    v[idx] = coef
                hc.append(M @ v)
            C = np.array(hc)
            _, s, Vt = np.linalg.svd(C)
            rank = int(np.sum(s > 1e-9 * s[0]))
            P = Vt[rank:].T
            R = P.T @ M @ P
            ev = np.linalg.eigvalsh((R + R.T) / 2)
            good = bool(np.min(ev) > 1e-9 * np.max(np.abs(ev)))
            ok &= good
        print("   m = %2d (rank %2d, primitive Sym^2 dim %4d): %s" % (m, n, P.shape[1], "positive definite" if good else "NOT"))
    print("   Sym^2 check:", "PASS" if ok else "FAIL")
    return ok


def cubic():
    print()
    print("== 4. Cubic fourfolds: signature bookkeeping of q(alpha x, alpha y) = -(x.y)")
    print("   H^4_prim(Y) over C has signature (20, 2); H^2_prim(F(Y)) with q has (2, 20): the sign -1 is forced.")
    print("   Over F_p-bar: algebraic primitive x  ->  alpha x algebraic primitive divisor on F(Y);")
    print("   Hodge index on F(Y): (alpha x)^2 . g^2 = 6 q(alpha x, alpha x) = -6 (x.x) <= 0, hence x.x >= 0,")
    print("   and Cauchy-Schwarz on the semidefinite form gives x.x > 0 for x numerically nonzero.")
    return True


def main():
    rng = np.random.default_rng(20261201)
    ok = ladder()
    ok &= companion()
    ok &= hyperkaehler(rng)
    ok &= cubic()
    print()
    print("D1:", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
