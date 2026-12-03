"""The standard planes of the Fermat fourfolds of degree m = 3, 4, 5 and the lattices they span (AHM IV, section on
Fermat fourfolds).

  python -B fermat_planes.py

The planes x_a = e1 x_b, x_c = e2 x_d, x_e = e3 x_f, for a pairing {a,b},{c,d},{e,f} of {0..5} and e_k with e_k^m = -1,
lie on the Fermat hypersurface x_0^m + ... + x_5^m = 0 (x_a^m + x_b^m = (e1^m + 1) x_b^m = 0); there are 15 m^3 of them.  We work over F_p with p = 1 (mod 2m), where all
such e_k exist, compute the dimension of the intersection of every two planes, the intersection numbers by Lemma
herm-intersections (P.P = m^2 - 3m + 3, line: 2 - m, point: 1, empty: 0), the rank of the Gram matrix modulo 32749, positivity of
the Gram matrix of a basis (exact LDL for m = 3, 4; certified floating-point eigenvalue for m = 5), and the determinant of the
lattice spanned (invariant factors).  Intersection numbers of cycles defined over Z[zeta_2m, 1/m] do not depend on the
characteristic, so the Gram matrix is that of the planes over C.
"""
import random
import sys
from itertools import product

import numpy as np

import hermitian_planes as hp
from fermat_cubic_planes import pairings, rank


class Fp:
    def __init__(self, p):
        self.p = p
        self.ext = False

    def mul(self, x, y):
        return (x * y) % self.p

    def add(self, x, y):
        return (x + y) % self.p

    def neg(self, x):
        return (-x) % self.p

    def zero(self):
        return 0

    def one(self):
        return 1

    def inv(self, x):
        return pow(x, self.p - 2, self.p)

    def is_zero(self, x):
        return x % self.p == 0


def planes(F, m):
    roots = [x for x in range(1, F.p) if pow(x, m, F.p) == F.p - 1]
    assert len(roots) == m
    res = []
    for pr in pairings():
        for cs in product(roots, repeat=3):
            eqs = []
            for (a, b), c in zip(pr, cs):
                row = [0] * 6
                row[a] = 1
                row[b] = (-c) % F.p
                eqs.append(row)
            res.append(eqs)
    return res


def gram(F, P, m):
    n = len(P)
    G = np.zeros((n, n), dtype=np.int64)
    for i in range(n):
        G[i, i] = m * m - 3 * m + 3
        for j in range(i + 1, n):
            r = rank(F, P[i] + P[j])
            dim = 6 - r - 1
            G[i, j] = G[j, i] = {-1: 0, 0: 1, 1: 2 - m}[dim]
    return G


def main():
    ok = True
    for m, p in [(3, 7), (4, 17), (5, 11)]:
        F = Fp(p)
        for eqs in planes(F, m)[:50]:
            # a point of the plane: solve x_a = e x_b on each pair with x_b = 1; check it lies on the Fermat hypersurface
            x = [0] * 6
            for row in eqs:
                a = row.index(1)
                b = next(j for j in range(6) if j != a and row[j])
                x[b] = 1
                x[a] = (-row[b]) % p
            ok &= sum(pow(v, m, p) for v in x) % p == 0
    print("sample planes lie on the Fermat hypersurfaces:", ok)
    for m, p in [(3, 7), (4, 17), (5, 11)]:
        F = Fp(p)
        P = planes(F, m)
        G = gram(F, P, m)
        r = hp.rank_mod(G)
        sub = hp.independent_subset(G, r)
        Gs = G[np.ix_(sub, sub)]
        if m <= 4:
            piv = hp.ldl_pivots(Gs)
            pos = all(x > 0 for x in piv)
            how = "exact LDL"
        else:
            lam = np.linalg.eigvalsh(Gs.astype(float))
            delta = 10 * len(sub) * np.finfo(float).eps * float(np.abs(Gs).sum(axis=1).max())
            pos = lam.min() > delta
            how = "eigenvalue %.4f > %.1e" % (lam.min(), delta)
        D = hp.lattice_det_snf(G, r, random.Random(m))
        ok &= pos
        print("m = %d over F_%d : %d planes, rank %d, positive definite (%s): %s, determinant %d = %s"
              % (m, p, len(P), r, how, pos, D, hp.factor_small(D)))
    print()
    print("FERMAT PLANES:", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
