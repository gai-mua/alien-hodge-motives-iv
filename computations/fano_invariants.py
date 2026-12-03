"""Invariants of the schemes of lines of complete intersections, by Bott's residue formula on the Grassmannian
(AHM IV, section on Fano complete intersections).

  python -B fano_invariants.py

For a smooth complete intersection X of multidegree (d_1..d_r) in P^N whose scheme of lines F = F(X) is smooth of the
expected dimension m = 2(N-1) - sum (d_i + 1), F is the zero scheme of a regular section of E = (+) Sym^{d_i} S^dual on
G = G(2, N+1).  For a class phi on G, int_F phi = int_G phi . c_top(E), and T_F = T_G - E in K-theory.  We compute, by
the localisation formula for the torus of diagonal matrices (fixed points: coordinate lines {i,j}; S has weights
t_i, t_j, the Pluecker class g restricts to -(t_i + t_j), T_G has weights t_k - t_i, t_k - t_j for k not in {i,j}),
in exact rational arithmetic:
  * the degree int_F g^m of F in the Pluecker embedding;
  * the Euler number e(F) = int_F c_m(T_F);
  * the chi_y-genus chi_y(F) = int_F prod_{roots x of T_F} Q_y(x), Q_y(x) = x (1 + y e^{-x(1+y)}) / (1 - e^{-x(1+y)}),
    hence chi(O_F) = chi_0 and the signature-type sums;
  * for surfaces, K_F^2 = int_F c_1(T_F)^2 and the Noether check chi(O_F) = (K^2 + e)/12.
Self-tests: 27 lines on a cubic surface, 2875 lines on a quintic threefold, degree 108 of the variety of lines of a cubic
fourfold and its chi_y-genus, which is that of a hyperkaehler fourfold of K3^[2]-type (Hodge numbers 1, 21, 232 in the
middle row: chi_0 = 3, chi_1 = -42, chi_2 = 234 ... computed from h^{p,q}).
"""
from fractions import Fraction
from itertools import combinations
from math import comb, factorial


def poly_mul(a, b, D):
    r = [Fraction(0)] * (D + 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b[:D + 1 - i]):
            if y:
                r[i + j] += x * y
    return r


def todd_like(D):
    """Coefficients of t/(1 - e^{-t}) up to t^D."""
    # 1/(1 - e^{-t}) * t = 1 / (sum_{k>=0} (-1)^k t^k / (k+1)!)
    s = [Fraction((-1) ** k, factorial(k + 1)) for k in range(D + 1)]
    inv = [Fraction(0)] * (D + 1)
    inv[0] = 1 / s[0]
    for n in range(1, D + 1):
        inv[n] = -sum(s[k] * inv[n - k] for k in range(1, n + 1)) / s[0]
    return inv


def Qy_series(y, D):
    """Q_y(x) = x (1 + y e^{-ax}) / (1 - e^{-ax}), a = 1 + y, as a power series in x up to x^D (y != -1)."""
    a = 1 + y
    td = todd_like(D)                       # t/(1-e^{-t})
    # x/(1 - e^{-ax}) = (1/a) * (ax)/(1-e^{-ax})
    base = [td[k] * a ** k / a for k in range(D + 1)]
    expo = [Fraction((-a) ** k, factorial(k)) for k in range(D + 1)]   # e^{-ax}
    num = [Fraction(1) if k == 0 else Fraction(0) for k in range(D + 1)]
    num = [num[k] + y * expo[k] for k in range(D + 1)]
    return poly_mul(num, base, D)


def series_inv(s, D):
    inv = [Fraction(0)] * (D + 1)
    inv[0] = 1 / s[0]
    for n in range(1, D + 1):
        inv[n] = -sum(s[k] * inv[n - k] for k in range(1, n + 1)) / s[0]
    return inv


def scaled(series, w, D):
    """series(w * lambda) as a polynomial in lambda."""
    return [series[k] * Fraction(w) ** k for k in range(D + 1)]


def fixed_data(N, degs, t):
    pts = []
    for i, j in combinations(range(N + 1), 2):
        T = [t[k] - t[i] for k in range(N + 1) if k not in (i, j)] + [t[k] - t[j] for k in range(N + 1) if k not in (i, j)]
        E = [-(a * t[i] + (d - a) * t[j]) for d in degs for a in range(d + 1)]
        g = -(t[i] + t[j])
        pts.append((T, E, g))
    return pts


def integrate(N, degs, t, integrand):
    """int_F of a class given by integrand(T, E, g, D) -> polynomial in lambda; returns the coefficient of lambda^D summed
    with the localisation weights, D = dim G."""
    D = 2 * (N - 1)
    total = Fraction(0)
    for T, E, g in fixed_data(N, degs, t):
        poly = integrand(T, E, g, D)
        ctop = Fraction(1)
        for e in E:
            ctop *= e
        eT = Fraction(1)
        for w in T:
            eT *= w
        # the integrand returns phi(lambda * roots) for the class on F; multiply by c_top(E), of degree rank E
        rk = len(E)
        coeff = poly[D - rk] if D - rk >= 0 else Fraction(0)
        total += coeff * ctop / eT
    return total


def invariants(N, degs, t=None):
    if t is None:
        t = [Fraction(3 * k * k + 7 * k + 1) for k in range(N + 1)]
    m = 2 * (N - 1) - sum(d + 1 for d in degs)
    res = {"m": m}
    res["degree"] = integrate(N, degs, t, lambda T, E, g, D: [Fraction(g) ** m if k == m else Fraction(0) for k in range(D + 1)])

    def chern(T, E, g, D):
        p = [Fraction(1)] + [Fraction(0)] * D
        for w in T:
            p = poly_mul(p, [Fraction(1), Fraction(w)] + [Fraction(0)] * (D - 1), D)
        for e in E:
            p = poly_mul(p, series_inv([Fraction(1), Fraction(e)] + [Fraction(0)] * (D - 1), D), D)
        return p
    # c(T_F) as a polynomial in lambda: the degree-k part is c_k
    res["euler"] = integrate(N, degs, t, lambda T, E, g, D: [chern(T, E, g, D)[k] if k == m else Fraction(0) for k in range(D + 1)])
    if m >= 2:
        def c1sq(T, E, g, D):
            c = chern(T, E, g, D)
            c1 = c[1]
            return [c1 * c1 if k == 2 else Fraction(0) for k in range(D + 1)] if m == 2 else [Fraction(0)] * (D + 1)
        if m == 2:
            res["K2"] = integrate(N, degs, t, c1sq)

    def chiy_at(y):
        def f(T, E, g, D):
            Q = Qy_series(Fraction(y), D)
            Qi = series_inv(Q, D)
            p = [Fraction(1)] + [Fraction(0)] * D
            for w in T:
                p = poly_mul(p, scaled(Q, w, D), D)
            for e in E:
                p = poly_mul(p, scaled(Qi, e, D), D)
            return [p[k] if k == m else Fraction(0) for k in range(D + 1)]
        return integrate(N, degs, t, f)
    xs = list(range(m + 1))
    vals = [chiy_at(x) for x in xs]
    # interpolate the polynomial chi_y of degree m
    coeffs = [Fraction(0)] * (m + 1)
    for i, xi in enumerate(xs):
        basis = [Fraction(1)]
        den = Fraction(1)
        for j, xj in enumerate(xs):
            if j != i:
                basis = [Fraction(0)] + basis
                for k in range(len(basis) - 1):
                    basis[k] -= xj * basis[k + 1]
                den *= (xi - xj)
        for k in range(m + 1):
            coeffs[k] += vals[i] * basis[k] / den
    res["chiy"] = coeffs
    return res


def main():
    ok = True
    # self-tests: lines on the cubic surface and on the quintic threefold (m = 0: the "degree" is the number of lines)
    ok &= invariants(3, [3])["degree"] == 27
    ok &= invariants(4, [5])["degree"] == 2875
    cub = invariants(5, [3])
    # K3^[2]-type: h^{p,q}: h00=1,h11=21,h20=1,h22=232,h31=21,h40=1, odd zero; chi_p = sum_q (-1)^q h^{p,q}
    # chi_0 = 1 + 1 + 1 = 3, chi_1 = -(21 + 21 + ... ) : h^{1,1}=21, h^{1,3}=21 -> chi_1 = -42; chi_2 = 1 + 232 + 1 = 234
    ok &= cub["degree"] == 108 and cub["chiy"][:3] == [3, -42, 234] and cub["euler"] == 324
    print("self-tests (27 lines, 2875 lines, cubic fourfold: degree 108, chi_y = 3 - 42y + 234y^2 - ..., e = 324):",
          "PASS" if ok else "FAIL")
    print()
    print("%-14s %-3s %-3s %-12s %-10s %-10s %s" % ("type", "N", "m", "degree", "e(F)", "chi(O_F)", "chi_y coefficients / K^2"))
    rows = [(5, [2]), (5, [3]), (5, [4]), (5, [5]), (6, [2, 2]), (6, [2, 3]), (6, [2, 4]), (6, [3, 3]),
            (7, [2, 2, 2]), (7, [2, 2, 3]), (8, [2, 2, 2, 2])]
    for N, degs in rows:
        r = invariants(N, degs)
        extra = ""
        if r["m"] == 2:
            K2 = r["K2"]
            ok &= (K2 + r["euler"]) == 12 * r["chiy"][0]
            extra = "K^2 = %s" % K2
        print("%-14s %-3d %-3d %-12s %-10s %-10s %s %s" % (str(tuple(degs)), N, r["m"], r["degree"], r["euler"], r["chiy"][0],
                                                     [int(c) if c.denominator == 1 else c for c in r["chiy"]], extra))
    print()
    print("FANO INVARIANTS:", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
