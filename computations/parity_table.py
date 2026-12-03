"""The negative index s of the Betti lattice H^4 of complete intersection fourfolds and its class modulo four (AHM IV,
Corollary cor:parity and Table tab:parity).

  python -B parity_table.py

For a smooth complete intersection fourfold the lattice H^4(X,Z) is unimodular (Poincare duality, no torsion), of signature
(b_4 - s, s) with s = 2 h^{3,1} (Lemma hl-signature: the real points of type (3,1)+(1,3) are negative, those of type (4,0)+(0,4)
and (2,2) positive). Its Hasse invariant at the infinite place is (-1)^{s(s-1)/2}; it is -1 exactly when s = 2 mod 4.
"""
from ci_hodge import middle_hodge

TYPES = [(3,), (4,), (5,), (6,), (7,), (2, 3), (2, 4), (3, 3), (2, 2, 2), (2, 2, 3), (2, 2, 2, 2), (2, 5), (3, 4)]


def main():
    ok = True
    print("%-14s %6s %6s %6s %8s %s" % ("type", "h40", "h31", "b4", "s", "s mod 4, eps_inf"))
    for degs in TYPES:
        n = 4 + len(degs)
        h = middle_hodge(n, degs)  # h^{4,0}, h^{3,1}, h^{2,2}, h^{1,3}, h^{0,4}
        h40, h31 = h[0], h[1]
        b4 = sum(h)
        s = 2 * h31
        eps = (-1) ** (s * (s - 1) // 2)
        ok &= (eps == -1) == (s % 4 == 2)
        print("%-14s %6d %6d %6d %8d %d, %+d" % (str(degs), h40, h31, b4, s, s % 4, eps))
    print()
    print("PARITY TABLE:", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
