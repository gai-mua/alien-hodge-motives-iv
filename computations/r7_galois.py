"""Stage III, Galois side: is the R-block of each rank-7 world the Asai (tensor induction) of a 2-dimensional
representation rho of G_F, F = the discriminant field?

  python -B tools/r7_galois.py

Read-only input: out/m5/v20/rank7-exact-v2.json.

At a prime q SPLIT in F (q = Q Q'), Frobenius lies in G_F and R(Frob_q) = rho(Frob_Q) (x) rho(Frob_Q') up to a
twist.  Normalize both 2x2 factors to the unit circle, with eigenvalues {u, 1/u}, {v, 1/v} and traces a, b.
The palindromic quartic x^4 - e1 x^3 + e2 x^2 - e1 x + 1 of the R-block then satisfies

    e1 = a b,     e2 = a^2 + b^2 - 2.                                    (tensor identity, Lean: tensor_charpoly)

Write A_Q = q^{c/2} a, A_Q' = q^{c/2} b for the Hecke eigenvalues, c = 3 for weight (2,4) (worlds 0, 1, 3) and
c = 2 for parallel weight (3,3) (world 2).  Then

    P := A_Q A_Q' = q^c e1,     S2 := A_Q^2 + A_Q'^2 = q^c (e2 + 2),
    (A_Q + A_Q')^2 = S2 + 2P,   (A_Q - A_Q')^2 = S2 - 2P.

Tests at every split prime (prediction of the Asai structure with Hecke field F and pi^sigma = pi^c):
  (T1) P, S2 are integers;
  (T2) S2 + 2P is a perfect square  (A_Q + A_Q' in Z);
  (T3) S2 - 2P = d_F * (square)     (A_Q, A_Q' conjugate in F = Q(sqrt d_F));
  (T4) Ramanujan: |A_Q|, |A_Q'| <= 2 q^{c/2}.
At the inert primes the tool r7_structure.py already checked the Asai parameter T.
The output is the table of predicted Hecke eigenvalues A_Q = (s +- m sqrt d_F)/2.
"""
import io
import json
from math import isqrt, sqrt

import sympy as sp

DATA = r"F:/OpenSource/12 GAI-MUA Project/out/m5/v20/rank7-exact-v2.json"
DISC = {0: 2, 1: 10, 2: 2, 3: 30}
WEIGHT_C = {0: 3, 1: 3, 2: 2, 3: 3}
x = sp.symbols("x")


def sqfree(n):
    n = int(n)
    if n == 0:
        return 0
    s = -1 if n < 0 else 1
    f = sp.factorint(abs(n))
    r = 1
    for p, e in f.items():
        if e % 2:
            r *= p
    return s * r


def quartics(rest):
    co = [sp.Rational(c) for c in rest]
    P = sp.Poly(sum(c * x ** i for i, c in enumerate(co)), x, domain="QQ")
    out = []
    for g, m in sp.factor_list(P)[1]:
        g = sp.Poly(g, x)
        if g.degree() == 4:
            cs = g.all_coeffs()
            cs = [c / cs[0] for c in cs]
            out.append(cs)
    return out


def main():
    d = json.load(io.open(DATA, encoding="utf-8"))
    ok = True
    total = 0
    for wi, W in enumerate(d):
        dF, c = DISC[wi], WEIGHT_C[wi]
        print("== world %d   F = Q(sqrt %d)   weight %s" % (wi, dF, "(2,4)" if c == 3 else "(3,3)"))
        print("   %-4s %-8s %-10s %-10s %-6s %-6s %-6s %-6s  %s" % ("q", "(dF/q)", "P", "S2", "T1", "T2", "T3", "T4",
                                                                   "A_Q, A_Q'"))
        for r in W["rows"]:
            q = r["p"]
            if sp.jacobi_symbol(dF, q) != 1 or len(r["fits"]) != 1:
                continue
            f = r["fits"][0]
            qs = quartics(f["rest"])
            if len(qs) != 1:
                print("   %-4d R-quartic not isolated (%d quartic factors)" % (q, len(qs)))
                continue
            cs = qs[0]
            e1 = -cs[1]
            e2 = cs[2]
            P = sp.Integer(q) ** c * e1
            S2 = sp.Integer(q) ** c * (e2 + 2)
            t1 = P.q == 1 and S2.q == 1
            t2 = t1 and (S2 + 2 * P) >= 0 and isqrt(int(S2 + 2 * P)) ** 2 == int(S2 + 2 * P)
            dm = int(S2 - 2 * P) if t1 else None
            t3 = t1 and dm is not None and dm > 0 and sqfree(dm) == sqfree(dF) and (dm // dF) == isqrt(dm // dF) ** 2
            if t2 and t3:
                s = isqrt(int(S2 + 2 * P))
                m = isqrt(dm // dF)
                A1 = (s + m * sqrt(dF)) / 2
                A2 = (s - m * sqrt(dF)) / 2
                # the sign of the trace is not fixed by (P, S2); both signs give the same tests
                bound = 2 * q ** (c / 2)
                t4 = max(abs(A1), abs(A2)) <= bound + 1e-9
                pair = "(%d +- %d sqrt%d)/2  [|.| <= %.2f]" % (s, m, dF, bound)
            else:
                t4 = False
                pair = "-"
            good = t1 and t2 and t3 and t4
            ok &= good
            total += 1
            print("   %-4d %-8d %-10s %-10s %-6s %-6s %-6s %-6s  %s" % (q, 1, str(P), str(S2), t1, t2, t3, t4, pair))
    print()
    print("split primes tested: %d" % total)
    print("R7 GALOIS:", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
