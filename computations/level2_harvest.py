"""Harvest table for Theorem T-star in higher dimension: smooth complete intersections X of even dimension 2i
whose middle cohomology has Hodge level <= 2, with the expected dimension of the Fano scheme of (i-1)-planes.

  python -B tools/level2_harvest.py

Uses middle_hodge from tools/ci_hodge.py.  dim F_k(X) = (k+1)(N-k) - sum_j C(d_j + k, k) for X in P^N.
T-star needs a family of (i-1)-cycles whose cylinder map is onto H^{2i}_van (realized coniveau i-1); linear
(i-1)-planes are the natural candidate when dim F_{i-1} >= 2.
"""
import itertools
import sys
from math import comb

sys.path.insert(0, ".")
from ci_hodge import middle_hodge  # noqa: E402


def main():
    print("%-22s %-4s %-28s %-6s %-12s" % ("X", "dim", "middle Hodge h^{m,0}..h^{0,m}", "level", "dim F_{i-1}"))
    for m in (6, 8):
        i = m // 2
        for c in range(1, 4):
            N = m + c
            for degs in itertools.combinations_with_replacement(range(2, 6), c):
                if N + 1 - sum(degs) < 1:
                    continue
                hn = list(reversed(middle_hodge(N, list(degs))))
                level = 0
                for p in range(m + 1):
                    if hn[p] and p != m // 2:
                        level = max(level, abs(m - 2 * p))
                k = i - 1
                dimF = (k + 1) * (N - k) - sum(comb(d + k, k) for d in degs)
                if level <= 2 and any(hn[p] for p in range(m + 1) if p != i):
                    print("%-22s %-4d %-28s %-6d %-12d" % ("%s in P^%d" % (str(degs), N), m, str(hn), level, dimF))


if __name__ == "__main__":
    main()
