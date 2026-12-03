"""Stage III: exact structure of the rank-7 worlds (AHM I), read-only use of out/m5/v20/rank7-exact-v2.json.

  python -B tools/r7_structure.py

For each world and each prime the normalized non-Tate polynomial ("rest") is factored exactly over Q.
  * The S-block (Levelt +1, rank 3) contributes the Tate line L_S and a pair W.  For worlds 0, 1, 3 the pair is of
    Sym^2 type with integral traces: q^2 (t_W + 2) is a perfect square (S ~ Sym^2 of a rank-2 weight-2 piece);
    for world 2 the pair is of Sym^2 H^1(E)(-1) type: q (t_W + 2) is a perfect square.
  * At inert primes (det R = -1) the R-block (rank 4) is L+ + L- + U.  The remaining quadratic is U; its
    normalized trace t_U is the Asai parameter T of Theorem C (weight (2,4), worlds 0, 1, 3) or of its parallel
    weight-(3,3) analogue (world 2).  Checks: q^2 t_U is an integer, |t_U| < 2 (Ramanujan), and t_U not in
    {0, +-2} (the genericity condition (G) of Tian-Xiao).  The Gram matrix [[-2, T], [T, -2]] is then negative
    definite and, tensored with the negative coefficient pairing (AHM II C3), positive: the predicted bit is +.
"""
import io
import json
import sys
from math import isqrt

import sympy as sp

DATA = r"F:/OpenSource/12 GAI-MUA Project/out/m5/v20/rank7-exact-v2.json"
x = sp.symbols("x")


def is_square(n):
    n = sp.Rational(n)
    if n < 0 or n.q != 1:
        return False
    r = isqrt(int(n))
    return r * r == int(n)


def quad_factors(rest):
    co = [sp.Rational(c) for c in rest]
    P = sp.Poly(sum(c * x ** i for i, c in enumerate(co)), x, domain="QQ")
    out = []
    for g, m in sp.factor_list(P)[1]:
        g = sp.Poly(g, x)
        cs = g.all_coeffs()
        cs = [c / cs[0] for c in cs]
        out.append((g.degree(), cs, m))
    return out


def main():
    d = json.load(io.open(DATA, encoding="utf-8"))
    ok = True
    for wi, W in enumerate(d):
        w = W["world"]
        sym_scale = 1 if wi == 2 else 2      # world 2: q (t+2) square; others: q^2 (t+2) square
        print("== world %d  hodge %s  S-block %s  R-block Betti %s" % (wi, w["hodge"], w["blocks"]["1"][1],
                                                                       w["blocks"]["-1"][1]))
        print("   %-4s %-4s %-26s %-26s %-10s %-6s %-6s" % ("q", "det", "W (S-block) t_W", "U (R-block) t_U",
                                                          "q^2 t_U", "|T|<2", "(G)"))
        for r in W["rows"]:
            q = r["p"]
            if len(r["fits"]) > 1:
                continue  # ambiguous functional-equation sign: skipped (AHM-RESULTS 12.6)
            f = r["fits"][0]
            # det(R) = det(total) * det(S); det(S) = (3/q) in world 3 (SC2-RESULTS R2), trivial in worlds 0-2
            detS = sp.jacobi_symbol(3, q) if wi == 3 else 1
            detR = f["det"] * detS
            facs = quad_factors(f["rest"])
            quads = [(-cs[1]) for (deg, cs, m) in facs if deg == 2 for _ in range(m)]
            if detR != -1:
                print("   %-4d %+-4d (R split at q: no Tate line in R)" % (q, detR))
                continue
            if len(quads) != 2:
                print("   %-4d %+-4d unexpected factorization %s" % (q, detR, facs))
                ok = False
                continue
            sq = [t for t in quads if is_square(sp.Integer(q) ** sym_scale * (t + 2))]
            if len(sq) == 1:
                tW = sq[0]
                cands = [t for t in quads if t != tW] or [tW]
                tag = ""
            else:
                tW = None
                cands = quads
                tag = "  (W/U not separated; both candidates checked)"
            for tU in cands:
                integral = (sp.Integer(q) ** 2 * tU).q == 1
                ram = abs(tU) < 2
                gen = tU not in (0, 2, -2)
                ok &= integral and ram and gen
                print("   %-4d %+-4d %-26s %-26s %-10s %-6s %-6s%s" % (q, detR, str(tW) if tW is not None else "?",
                      str(tU), str(sp.Integer(q) ** 2 * tU), ram, gen, tag))
    print()
    print("R7 STRUCTURE:", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
