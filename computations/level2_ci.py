"""Complete intersections of even dimension 2i <= 12 whose primitive middle cohomology has Hodge level at most two, the
expected dimension m of their scheme of linear spaces of dimension i - 1, and, when m >= 2, the constant of the comparison
operator of the universal family (AHM IV, section on higher dimension).

  python -B level2_ci.py

A type (d_1..d_c), all d >= 2, in P^N with N = 2i + c.  Hodge level <= 2 means h^{2i,0} = ... = h^{i+2,i-2} = 0.
Linear spaces of dimension r = i - 1: m = (r+1)(N-r) - sum C(d+r, r).  The constant c is computed as in linear_constants.py.
"""
import itertools
from math import comb

from ci_hodge import middle_hodge
from linear_constants import constants


def level(hn):
    """hn listed by p = 0..n as h^{p, n-p}; level = max |p - q| with h^{p,q} != 0."""
    n = len(hn) - 1
    return max(abs(2 * p - n) for p, h in enumerate(hn) if h)


def main():
    rows = []
    ok = True
    for n in (4, 6, 8, 10, 12):
        i = n // 2
        for c in range(1, 8):
            N = n + c
            for degs in itertools.combinations_with_replacement(range(2, 7), c):
                if sum(degs) > N + 1 + 4:      # very negative index has large Hodge level
                    continue
                hn = middle_hodge(N, list(degs))
                lev = level(hn)
                if lev > 2:
                    continue
                if lev == 0 and degs != (2,) * len(degs):
                    pass
                r = i - 1
                m = (r + 1) * (N - r) - sum(comb(d + r, r) for d in degs)
                cval = None
                if m >= 2 and lev == 2 and N <= 13:
                    res = constants(N, list(degs), r)
                    cval = (-1) ** i * res["c"]
                    ok &= cval > 0
                rows.append((n, degs, N, list(reversed(hn)), lev, m, cval))
    print("%-4s %-16s %-3s %-44s %-5s %-4s %s" % ("dim", "type", "N", "middle Hodge numbers", "level", "m", "(-1)^i c"))
    for n, degs, N, hn, lev, m, cval in rows:
        if lev < 2:
            continue
        print("%-4d %-16s %-3d %-44s %-5d %-4d %s" % (n, str(degs), N, str(hn), lev, m, cval if cval is not None else "-"))
    print()
    print("LEVEL 2 CI:", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
