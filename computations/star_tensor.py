"""Kleiman's star operator on tensor products of Lefschetz modules (AHM IV, section on products).

  python -B star_tensor.py

A Lefschetz module of dimension d: a graded Q-vector space V = (+) V^n, n = 0..2d, with L of degree 2 and the hard Lefschetz
property, the sl2-triple (L, Theta = n - d, Lambda).  Kleiman's operator: star(L^r x) = (-1)^{n(n+1)/2} r!/(d-n-r)! L^{d-n-r} x for x
primitive of degree n.  For the irreducible modules V(n, d) = span of L^r x, r = 0..d-n, and the tensor product of V(n, d) and
V(n', e) as a Lefschetz module of dimension d + e (L = L (x) 1 + 1 (x) L), we compute the star operator of the product from its
primitive decomposition and compare it with star (x) star.  Exact rational arithmetic.
"""
from fractions import Fraction
from itertools import product
from math import factorial

import sympy as sp


def module(n, d):
    """basis vectors indexed by r = 0..d-n (vector L^r x, degree n + 2r); returns L matrix and degrees."""
    m = d - n
    size = m + 1
    L = sp.zeros(size, size)
    for r in range(m):
        L[r + 1, r] = 1
    degs = [n + 2 * r for r in range(size)]
    return L, degs


def star_irred(n, d):
    m = d - n
    size = m + 1
    S = sp.zeros(size, size)
    sign = (-1) ** (n * (n + 1) // 2)
    for r in range(size):
        S[m - r, r] = sign * sp.Rational(factorial(r), factorial(m - r))
    return S


def star_general(L, degs, dim):
    """Star operator of a Lefschetz module given by L (matrix) and the degrees of the basis vectors."""
    N = L.shape[0]
    # Lambda via sl2: compute primitive vectors: x of degree k with L^{dim-k+1} x = 0
    deg_set = sorted(set(degs))
    basis_by_deg = {k: [i for i in range(N) if degs[i] == k] for k in deg_set}
    star = sp.zeros(N, N)
    images = []  # (vector, image)
    for k in deg_set:
        if k > dim:
            continue
        idx = basis_by_deg[k]
        # primitive subspace of degree k
        P = L ** (dim - k + 1)
        sub = P[:, idx]
        null = sub.nullspace()
        for v in null:
            x = sp.zeros(N, 1)
            for a, i in enumerate(idx):
                x[i] = v[a]
            sign = (-1) ** (k * (k + 1) // 2)
            for r in range(dim - k + 1):
                src = (L ** r) * x
                tgt = sign * sp.Rational(factorial(r), factorial(dim - k - r)) * (L ** (dim - k - r)) * x
                images.append((src, tgt))
    Msrc = sp.Matrix.hstack(*[a for a, b in images])
    Mtgt = sp.Matrix.hstack(*[b for a, b in images])
    return Mtgt * Msrc.inv()


def weyl_check(m):
    """w = exp(L) exp(-Lambda) exp(L) on the irreducible sl2-module of highest weight m: w(L^r x) = (-1)^r r!/(m-r)! L^{m-r} x."""
    n = m + 1
    L = sp.zeros(n, n)
    for r in range(m):
        L[r + 1, r] = 1
    H = sp.diag(*[-m + 2 * r for r in range(n)])
    c = [0] * (n + 1)
    for r in range(n - 1, -1, -1):
        c[r] = (-m + 2 * r) + c[r + 1]
    Lam = sp.zeros(n, n)
    for r in range(1, n):
        Lam[r - 1, r] = c[r]
    assert L * Lam - Lam * L == H
    w = sp.exp(L) * sp.exp(-Lam) * sp.exp(L)
    for r in range(n):
        e = sp.zeros(n, 1)
        e[m - r] = (-1) ** r * sp.Rational(factorial(r), factorial(m - r))
        if w[:, r] != e:
            return False
    return True


def main():
    ok = all(weyl_check(m) for m in range(0, 9))
    print("Weyl element: w(L^r x) = (-1)^r r!/(m-r)! L^{m-r} x for m = 0..8:", "PASS" if ok else "FAIL")
    worst = []
    for d, e in [(1, 1), (2, 1), (2, 2), (4, 1), (4, 2), (3, 3), (4, 4)]:
        for n in range(0, d + 1):
            for n2 in range(0, e + 1):
                L1, g1 = module(n, d)
                L2, g2 = module(n2, e)
                I1, I2 = sp.eye(L1.shape[0]), sp.eye(L2.shape[0])
                L = sp.kronecker_product(L1, I2) + sp.kronecker_product(I1, L2)
                degs = [a + b for a, b in product(g1, g2)]
                S = star_general(L, degs, d + e)
                S12 = sp.kronecker_product(star_irred(n, d), star_irred(n2, e))
                sign = None
                for s in (1, -1):
                    if S == s * S12:
                        sign = s
                # predicted sign: (-1)^{n n'}
                pred = (-1) ** (n * n2)
                good = sign == pred
                ok &= good
                if not good:
                    worst.append((d, e, n, n2, sign))
    print("star(V (x) W) = (-1)^{n n'} star(V) (x) star(W) for primitive degrees n, n' of the factors:", "PASS" if ok else "FAIL", worst[:5])
    print()
    print("STAR TENSOR:", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
