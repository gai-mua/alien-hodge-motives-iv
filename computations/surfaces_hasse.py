"""Surfaces in Fano complete intersection fourfolds, and the rational quadratic spaces of algebraic classes of supersingular
Fermat fourfolds (AHM IV, section on finite fields).

  python -B surfaces_hasse.py

(1) For a smooth surface S of degree d (with H = h|_S, canonical class K, topological Euler number e) in a smooth complete
    intersection fourfold X of multidegree (d_1..d_r) in P^N, the self-intersection formula S.S = c_2(N_{S/X}) and
    c(T_X|_S) = (1+H)^{N+1} / prod (1 + d_m H) = 1 + iota H + b H^2 give
        S.S = b d + iota (H.K) + K^2 - e,   iota = N + 1 - sum d_m,   b = C(N+1,2) - (N+1) s1 + s1^2 - s2,
    s1 = sum d_m, s2 = sum_{m<m'} d_m d_m'.  Positivity of the intersection form on algebraic classes (Theorems B, C) gives
    delta S.S >= d^2 with delta = prod d_m; the "discriminant" D = delta S.S - d^2 is >= 0.
    Self-test on the cubic fourfold: plane, cubic scroll, quartic scroll, quintic del Pezzo, Veronese surface give
    S.S = 3, 7, 10, 13, 12 and D = 8, 12, 14, 14, 20 (Hassett's discriminants).
(2) Degree bounds for K3 and abelian surfaces from D >= 0.
(3) Hasse invariants (product over i<j of Hilbert symbols) of <1>^a + <-1>^b at 2 and at infinity, for the Betti forms of
    the cubic, quartic and quintic fourfolds, and the invariants forced on the positive definite rational quadratic space
    of algebraic classes of a supersingular member at a prime p (equal to the Betti ones at l != p, product formula at p).
"""
from math import comb


def ci_coeffs(N, degs):
    s1 = sum(degs)
    s2 = sum(degs[i] * degs[j] for i in range(len(degs)) for j in range(i + 1, len(degs)))
    iota = N + 1 - s1
    b = comb(N + 1, 2) - (N + 1) * s1 + s1 * s1 - s2
    delta = 1
    for d in degs:
        delta *= d
    return iota, b, delta


def selfint(N, degs, d, HK, K2, e):
    iota, b, delta = ci_coeffs(N, degs)
    S2 = b * d + iota * HK + K2 - e
    return S2, delta * S2 - d * d


SURFACES_CUBIC = [  # name, degree, H.K, K^2, e
    ("plane", 1, -3, 9, 3),
    ("cubic scroll", 3, -5, 8, 4),
    ("quartic scroll (P1xP1, O(1,2))", 4, -6, 8, 4),
    ("quintic del Pezzo surface", 5, -5, 5, 7),
    ("Veronese surface", 4, -6, 9, 3),
    ("cubic surface h^2", 3, -3, 3, 9),
]


def hasse_pm(a, b):
    """Hasse invariant of <1>^a + <-1>^b at 2 and at infinity: (-1,-1)^{C(b,2)} at both."""
    s = (-1) ** comb(b, 2)
    return s, s


def main():
    ok = True
    print("(1) surfaces in the cubic fourfold: S.S and D = 3 S.S - d^2")
    expect = [(3, 8), (7, 12), (10, 14), (13, 14), (12, 20), (3, 0)]
    for (name, d, HK, K2, e), ex in zip(SURFACES_CUBIC, expect):
        S2, D = selfint(5, [3], d, HK, K2, e)
        ok &= (S2, D) == ex
        print("   %-34s d = %-2d S.S = %-3d D = %d" % (name, d, S2, D))
    print()
    print("   coefficients (iota, b, delta) for the Fano types:")
    for N, degs in [(5, [2]), (5, [3]), (5, [4]), (5, [5]), (6, [2, 2]), (6, [2, 3]), (6, [2, 4]), (6, [3, 3]), (7, [2, 2, 2]),
                    (7, [2, 2, 3]), (8, [2, 2, 2, 2])]:
        print("     %-14s %s" % (str(tuple(degs)), ci_coeffs(N, degs)))
    print()
    print("(2) degree bounds from D >= 0")
    for N, degs, name in [(5, [3], "cubic"), (5, [4], "quartic"), (5, [5], "quintic"), (6, [2, 3], "(2,3)"), (7, [2, 2, 2], "(2,2,2)")]:
        k3 = [d for d in range(1, 400) if selfint(N, degs, d, 0, 0, 24)[1] >= 0]
        ab = [d for d in range(1, 400) if selfint(N, degs, d, 0, 0, 0)[1] >= 0]
        print("   %-8s K3 surfaces: %s <= d <= %s ; abelian surfaces: d <= %s" % (name, min(k3), max(k3), max(ab)))
        if name == "cubic":
            ok &= (min(k3), max(k3), max(ab)) == (6, 12, 18)
        if name == "quartic":
            ok &= (min(k3), max(k3), max(ab)) == (4, 24, 28)
    print()
    print("(3) Hasse invariants of the Betti form and of the algebraic form (supersingular, odd p)")
    for name, n, s in [("cubic", 23, 2), ("quartic", 184, 42), ("quintic", 821, 240)]:
        e2, einf = hasse_pm(n - s, s)
        # algebraic: positive definite, eps_inf = 1, eps_l = Betti at l != p (l = 2 included for odd p), product = 1
        alg2, alginf = e2, 1
        algp = alg2 * alginf  # product over {2, p, inf} must be 1, the other places being 1
        print("   %-8s dim %-4d Betti (+,-) = (%d,%d): eps_2 = %+d eps_inf = %+d ; algebraic: eps_2 = %+d eps_p = %+d eps_inf = +1"
              % (name, n, n - s, s, e2, einf, alg2, algp))
        if name == "cubic":
            ok &= (e2, einf, algp) == (-1, -1, -1)
        if name == "quintic":
            ok &= (e2, einf, algp) == (1, 1, 1)
    print()
    print("SURFACES HASSE:", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
