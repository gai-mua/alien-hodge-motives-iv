"""Fermat fourfolds of degree m = 3..12: middle Hodge numbers, Betti signature of the primitive part, and the primes p < 200
with p^nu = -1 (mod m) for some nu (supersingular reduction, Shioda--Katsura) (AHM IV, section on supersingular reductions).

  python -B fermat_table.py
"""
from ci_hodge import middle_hodge


def supersingular(p, m):
    if m % p == 0:
        return False
    x = p % m
    for _ in range(2 * m):
        if x == m - 1:
            return True
        x = (x * p) % m
    return False


def primes(n):
    return [q for q in range(2, n) if all(q % d for d in range(2, int(q ** 0.5) + 1))]


def main():
    ok = True
    print("%-4s %-34s %-14s %s" % ("m", "middle Hodge h^{4,0}..h^{0,4}", "signature", "supersingular primes < 100"))
    for m in range(3, 13):
        hn = list(reversed(middle_hodge(5, [m])))
        h40, h31, h22 = hn[0], hn[1], hn[2]
        pos, neg = 2 * h40 + h22 - 1, 2 * h31
        ss = [p for p in primes(100) if supersingular(p, m)]
        if m == 6:
            ok &= hn == [1, 426, 1752, 426, 1] and (pos, neg) == (1753, 852)
        print("%-4d %-34s (%d, %d)%s %s" % (m, hn, pos, neg, " " * max(1, 14 - len("(%d, %d)" % (pos, neg))), ss))
    print()
    print("FERMAT TABLE:", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
