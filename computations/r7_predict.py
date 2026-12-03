"""Predicted Hecke eigenvalues at inert primes for the rank-seven motives (AHM IV, Table tab:r7-predict).

  python -B r7_predict.py

Reads r7_structure.out (same directory): at each inert prime where the non-Tate block U of R is separated, a_q = q^3 t_U for
weight (2,4) (data 0, 1, 3) and q^2 t_U for parallel weight (3,3) (datum 2); checks the Ramanujan bound |a_q| < 2 q^c.
"""
import re
from fractions import Fraction

C = {0: 3, 1: 3, 2: 2, 3: 3}


def main():
    ok = True
    cur = None
    for line in open("r7_structure.out", encoding="utf-8"):
        m = re.match(r"== world (\d)", line)
        if m:
            cur = int(m.group(1))
            continue
        m = re.match(r"\s+(\d+)\s+-1\s+(-?\d+/\d+)\s+(-?\d+/\d+)\s+(-?\d+)\s", line)
        if m and cur is not None:
            q = int(m.group(1))
            t = Fraction(m.group(3))
            c = C[cur]
            a = q ** c * t
            good = a.denominator == 1 and abs(a) < 2 * q ** c
            ok &= good
            print("datum %d  q = %-4d  t_U = %-14s a_q = %s  %s" % (cur, q, t, a, "ok" if good else "FAIL"))
    print()
    print("R7 PREDICT:", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
