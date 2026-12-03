"""Tables of complete intersection fourfolds for AHM IV (Sections 8 and 15).

  python -B ci_tables.py

(1) Fano complete intersection fourfolds X of multidegree (d_1..d_r) in P^N: the dimension of the Fano scheme of lines
    F(X) = 2(N-1) - sum(d_m + 1) and its canonical class omega_F = O(sum d_m(d_m+1)/2 - N - 1) in the Pluecker embedding
    (adjunction for the zero scheme of a section of (+) Sym^{d_m} S^dual on G(2, N+1), whose canonical class is O(-N-1),
    with c_1(Sym^d S^dual) = d(d+1)/2 times the Pluecker class).  Self-test: the cubic fourfold has omega_F trivial.
(2) Complete intersection fourfolds of index 0 (Calabi-Yau) and of index -1: middle Hodge numbers and the signature of the
    intersection form on the real primitive cohomology (Hodge-Riemann: (4,0)+(0,4) and (2,2) positive, (3,1)+(1,3) negative).
Uses the exact chi_y computation of ci_hodge.py (same directory).
"""
import itertools
import sys

sys.path.insert(0, ".")
from ci_hodge import middle_hodge  # noqa: E402


def fano_rows():
    rows = []
    for c in range(1, 5):
        n = 4 + c
        for degs in itertools.combinations_with_replacement(range(2, 8), c):
            index = n + 1 - sum(degs)
            if index < 1:
                continue
            dimF = 2 * (n - 1) - sum(d + 1 for d in degs)
            kF = sum(d * (d + 1) // 2 for d in degs) - n - 1
            hn = middle_hodge(n, list(degs))
            rows.append((degs, n, index, dimF, kF, hn[3]))
    return rows


def wall_rows():
    rows = []
    for c in range(1, 6):
        n = 4 + c
        for degs in itertools.combinations_with_replacement(range(2, 9), c):
            index = n + 1 - sum(degs)
            if index not in (0, -1):
                continue
            hn = middle_hodge(n, list(degs))
            h40, h31, h22 = hn[4], hn[3], hn[2]
            rows.append((degs, n, index, (h40, h31, h22, h31, h40), ((h22 - 1) + 2 * h40, 2 * h31)))
    return rows


def main():
    ok = True
    fr = fano_rows()
    cubic = [r for r in fr if r[0] == (3,) and r[1] == 5][0]
    ok &= cubic[4] == 0 and cubic[3] == 4
    print("(1) Fano complete intersection fourfolds: Fano scheme of lines")
    print("   %-14s %-4s %-6s %-6s %-14s %s" % ("type", "N", "index", "dim F", "omega_F = O(k)", "h^{3,1}(X) <= h^{2,0}(F)"))
    for degs, n, index, dimF, kF, h31 in fr:
        print("   %-14s %-4d %-6d %-6d k = %-10d %d" % (str(degs), n, index, dimF, kF, h31))
    print()
    print("(2) complete intersection fourfolds of index 0 and -1")
    print("   %-16s %-4s %-6s %-34s %s" % ("type", "N", "index", "middle Hodge numbers", "signature"))
    wr = wall_rows()
    sextic = [r for r in wr if r[0] == (6,)][0]
    ok &= sextic[3] == (1, 426, 1752, 426, 1) and sextic[4] == (1753, 852)
    for degs, n, index, hn, sig in wr:
        print("   %-16s %-4d %-6d %-34s (%d, %d)" % (str(degs), n, index, str(list(hn)), sig[0], sig[1]))
    print()
    print("CI TABLES:", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
