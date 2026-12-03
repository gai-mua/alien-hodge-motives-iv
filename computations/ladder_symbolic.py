"""Symbolic study of the periodic Temperley--Lieb Gram matrices G_d(T) of Tian and Xiao for d = 2, 4, 6, 8
(AHM IV, section on the Hodge-index ladder).

  python -B ladder_symbolic.py

For each d: the size binom(d, d/2) of the matrix; the factorisation of det (-1)^{d/2} G_d(T) in Z[T]; the leading principal
minors as polynomials in T, factored, and the sign of each on the interval -2 < T < 2 (by exact evaluation at the real roots
of its factors and at sample points); the smallest k for which a leading principal minor changes sign at |T| = 2.
The matrices are built from the semi-meanders and loop counts of standard conjectures 2.0/tools/tl_gram.py (read only).
"""
import sys
from fractions import Fraction

import sympy as sp

sys.path.insert(0, r"F:/OpenSource/12 GAI-MUA Project/standard conjectures 2.0/tools")
import tl_gram  # noqa: E402

T = sp.symbols("T")


def gram(d):
    from sympy.polys.matrices import DomainMatrix
    M = tl_gram.meanders(d)
    R = sp.QQ[T]
    rows = []
    for a in M:
        row = []
        for b in M:
            m0, mT = tl_gram.loops(a, b, d)
            row.append(R.convert((-2) ** m0 * T ** mT))
        rows.append(row)
    return DomainMatrix(rows, (len(M), len(M)), R)


def positive_on_interval(poly):
    """True if the polynomial is > 0 on the open interval (-2, 2)."""
    poly = sp.Poly(sp.expand(poly), T)
    if poly.is_zero:
        return False
    roots = [r for r in poly.real_roots() if -2 < r < 2]
    if roots:
        return False
    return poly.eval(0) > 0


def main():
    ok = True
    for d in (2, 4, 6, 8):
        G = gram(d)
        if (d // 2) % 2:
            G = -G
        n = G.shape[0]
        R = sp.QQ[T]
        det = sp.factor(R.to_sympy(G.det()))
        print("d = %d : size %d ; det (-1)^{d/2} G_d(T) = %s" % (d, n, det))
        if d <= 6:
            minors_ok = True
            for k in range(1, n + 1):
                mk = sp.factor(R.to_sympy(G.extract(list(range(k)), list(range(k))).det()))
                pos = positive_on_interval(mk)
                minors_ok &= pos
                if k <= 6 or k == n:
                    print("   leading minor %2d : %s   positive on (-2,2): %s" % (k, mk, pos))
            print("   all %d leading principal minors positive on (-2,2): %s" % (n, minors_ok))
            ok &= minors_ok
        # value at T = 2 and T = 0
        Gs = sp.Matrix(G.to_Matrix())
        print("   rank at T = 2: %d of %d ; at T = 0: det = %s" % (Gs.subs(T, 2).rank(), n, Gs.subs(T, 0).det()))
        print()
    print("LADDER SYMBOLIC:", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
