"""Hodge numbers of smooth complete intersections, Fano index, and the dimension of the Fano scheme of lines.

  python -B tools/ci_hodge.py

chi_y(X) = int_X prod_roots Q_y, Q_y(x) = x (1 + y e^{-x(1+y)}) / (1 - e^{-x(1+y)}) (Hirzebruch); for X = (d_1..d_c) in P^n,
chi_y = [h^m] Q_y(h)^{n+1} / prod Q_y(d_i h) * prod d_i, m = n - c.  Off the middle degree h^{p,q} = delta_{pq}
(Lefschetz), so the middle Hodge numbers follow from chi^p = sum_q (-1)^q h^{p,q}.

Prints, for every Fano complete intersection fourfold (and the cubic sixfold), the middle Hodge numbers, the
Hodge level, the index and dim F_1 = 2(n-1) - sum(d_i + 1).  Self-test: the cubic fourfold (1, 21, 1) and the
quartic K3 surface (1, 20, 1).
"""
import itertools
from fractions import Fraction
from math import factorial


def ser_mul(a, b, N):
    out = [Fraction(0)] * (N + 1)
    for i, ai in enumerate(a[:N + 1]):
        if ai:
            for j, bj in enumerate(b[:N + 1 - i]):
                out[i + j] += ai * bj
    return out


def ser_inv(a, N):
    out = [Fraction(0)] * (N + 1)
    out[0] = 1 / a[0]
    for k in range(1, N + 1):
        out[k] = -sum(a[j] * out[k - j] for j in range(1, k + 1)) / a[0]
    return out


def todd_like(N):
    """t / (1 - e^{-t}) as a power series (inverse of sum (-1)^k t^k / (k+1)!)."""
    return ser_inv([Fraction((-1) ** k, factorial(k + 1)) for k in range(N + 1)], N)


def Q_series(yv, scale, N):
    """Hirzebruch Q_y(scale * h) = (1/a)(1 + y e^{-a s h}) * (a s h)/(1 - e^{-a s h}), a = 1 + y, polynomial form."""
    a = 1 + yv
    first = [Fraction(1)] + [yv * Fraction((-1) ** j) * a ** (j - 1) * Fraction(scale) ** j / factorial(j) for j in range(1, N + 1)]
    T = todd_like(N)
    second = [T[k] * (a * scale) ** k for k in range(N + 1)]
    return ser_mul(first, second, N)


def chi_y_at(n, degs, yv):
    m = n - len(degs)
    expr = [Fraction(1)] + [Fraction(0)] * m
    q = Q_series(yv, 1, m)
    for _ in range(n + 1):
        expr = ser_mul(expr, q, m)
    for d in degs:
        expr = ser_mul(expr, ser_inv(Q_series(yv, d, m), m), m)
    deg = 1
    for d in degs:
        deg *= d
    return expr[m] * deg


def chi_y(n, degs):
    """Coefficients chi^0..chi^m of chi_y, by evaluation at y = 0..m and Lagrange interpolation."""
    m = n - len(degs)
    xs = list(range(m + 1))
    vals = [chi_y_at(n, degs, Fraction(x)) for x in xs]
    coeffs = [Fraction(0)] * (m + 1)
    for i, xi in enumerate(xs):
        basis = [Fraction(1)]
        denom = Fraction(1)
        for j, xj in enumerate(xs):
            if j != i:
                basis = [Fraction(0)] + basis
                for k in range(len(basis) - 1):
                    basis[k] -= xj * basis[k + 1]
                denom *= (xi - xj)
        for k in range(m + 1):
            coeffs[k] += vals[i] * basis[k] / denom
    return coeffs


def middle_hodge(n, degs):
    m = n - len(degs)
    chi = chi_y(n, degs)
    hn = []
    for p in range(m + 1):
        if 2 * p == m:
            hn.append(int((-1) ** p * chi[p]))
        else:
            hn.append(int((-1) ** (m - p) * (chi[p] - (-1) ** p)))
    return hn  # h^{m,0}, ..., listed by p = 0..m as h^{p, m-p}


def main():
    ok = True
    t = middle_hodge(5, [3])
    ok &= (t[3], t[2], t[1]) == (1, 21, 1) and t[4] == 0
    k3 = middle_hodge(3, [4])
    ok &= (k3[2], k3[1], k3[0]) == (1, 20, 1)
    print("self-test (cubic fourfold h^{3,1},h^{2,2},h^{1,3} = 1,21,1; quartic K3 = 1,20,1):", "PASS" if ok else "FAIL")
    print()
    print("%-18s %-6s %-6s %-30s %-6s %-10s %s" % ("X", "index", "dimF1", "h^{4,0} h^{3,1} h^{2,2} (middle)", "level", "verdict",
          "real form of SO(V) (very general member)"))
    rows = []
    for c in range(1, 5):
        n = 4 + c
        for degs in itertools.combinations_with_replacement(range(2, 8), c):
            index = n + 1 - sum(degs)
            if index < 1:
                continue
            hn = middle_hodge(n, list(degs))
            h40, h31, h22 = hn[4], hn[3], hn[2]
            dimF = 2 * (n - 1) - sum(d + 1 for d in degs)
            level = 4 if h40 else (2 if h31 else 0)
            verdict = "M*-class" if (level <= 2 and dimF >= 2) else "-"
            rows.append((degs, n))
            # vanishing part V = H^4 minus the ambient h^2; Hodge-Riemann signs: (4,0),(2,2) positive, (3,1) negative
            sp, sm = (h22 - 1) + 2 * h40, 2 * h31
            herm = "Hermitian (K3 type)" if (h40 == 0 and h31 == 1) else ("level 0" if h31 == 0 else "non-Hermitian")
            print("%-18s %-6d %-6d %-30s %-6d %-10s SO(%d,%d) %s" % ("%s in P^%d" % (str(degs), n), index, dimF,
                  "%d %d %d" % (h40, h31, h22), level, verdict, sp, sm, herm))
    print()
    for (n, degs, name) in [(5, [6], "sextic fourfold (CY)"), (5, [7], "septic fourfold"), (7, [3], "cubic sixfold")]:
        hn = middle_hodge(n, degs)
        print("%-22s middle Hodge numbers h^{m,0}..h^{0,m}: %s" % (name, list(reversed(hn))))
    print()
    print("CI HODGE:", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
