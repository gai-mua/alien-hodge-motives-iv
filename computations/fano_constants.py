"""The scalar of the comparison operator for the Fano complete intersection fourfolds, by excess intersection and Bott's
residue formula (AHM IV, Proposition prop:ci-scalar and its computation).

  python -B fano_constants.py

X of multidegree (d_1..d_r) in P^N, dim 4; F = F(X) of dimension m; P = universal line, a P^1-bundle over F, with
p: P -> F, q: P -> X; alpha = p_* q^*: H^n(X) -> H^{n-2}(F).  Gamma = alpha^t o (cup g^{m-2}) o alpha is a
correspondence on X, acting on each H^{2j}(X); on H^4_prim it is -c, where int_F g^{m-2} alpha(x) alpha(y) = -c x.y.

(a) The Lefschetz trace: Gamma . Delta_X = sum_j tr(Gamma | H^{2j}(X)).  By the excess intersection formula for
    P x_F P -> X x X, whose preimage of the diagonal is the relative diagonal ~ P with excess bundle q^*T_X / T_{P/F},
        Gamma . Delta_X = int_P g^{m-2} c_3(q^*T_X - T_{P/F}).
(b) On the line Q h^j, Gamma acts by lambda_j = int_F g^{m-2} alpha(h^j) alpha(h^{4-j}) / deg X, and
        int_F g^{m-2} alpha(h^j) alpha(h^{4-j}) = int_{P x_F P} g^{m-2} xi_1^j xi_2^{4-j},   xi = q^*h.
(c) Hence c = (sum_j lambda_j - Gamma . Delta_X) / b_4^prim.

All integrals over F, P and P x_F P are computed on the Grassmannian G = G(2, N+1) and its projective bundles with the
torus of diagonal matrices (fixed points: a coordinate line {i, j}, and on each P^1-fibre the points e_i, e_j), times
c_top(E), E = (+) Sym^{d} S^dual.  At (line ij, point e_a, a in {i,j}, b the other index): xi = -t_a (O(-1) = line e_a),
T_{P/F} has weight t_b - t_a, g = -(t_i + t_j).  Exact rational arithmetic; generic integral weights.
Self-test: c = 6 for the cubic fourfold (Beauville-Donagi and Fujiki, q(g) = 6), b_4^prim = 22.
"""
from fractions import Fraction
from itertools import combinations, product

from ci_hodge import middle_hodge


def weights(N):
    return [Fraction(5 * k * k + 3 * k + 2) for k in range(N + 1)]


def tangent_G(t, i, j):
    return [t[k] - t[i] for k in range(len(t)) if k not in (i, j)] + [t[k] - t[j] for k in range(len(t)) if k not in (i, j)]


def E_weights(t, i, j, degs):
    return [-(a * t[i] + (d - a) * t[j]) for d in degs for a in range(d + 1)]


def prod(xs):
    r = Fraction(1)
    for x in xs:
        r *= x
    return r


def elem_sym(ws, k):
    """k-th elementary symmetric function of a list (Chern class of a sum of line bundles with these weights)."""
    e = [Fraction(1)] + [Fraction(0)] * k
    for w in ws:
        for s in range(k, 0, -1):
            e[s] += e[s - 1] * w
    return e[k]


def chern_series(pos, neg, k):
    """c_k of (sum of line bundles with weights pos) - (sum with weights neg)."""
    c = [Fraction(1)] + [Fraction(0)] * k
    for w in pos:
        for s in range(k, 0, -1):
            c[s] += c[s - 1] * w
    for w in neg:              # multiply by 1/(1 + w) = sum (-w)^n
        for s in range(1, k + 1):
            c[s] -= w * c[s - 1]
    return c[k]


def constants(N, degs):
    t = weights(N)
    m = 2 * (N - 1) - sum(d + 1 for d in degs)
    deg = prod([Fraction(d) for d in degs])
    tr_gamma = Fraction(0)       # int_P g^{m-2} c_3(q^*T_X - T_{P/F})
    lam = [Fraction(0)] * 5      # int_{PxP} g^{m-2} xi1^j xi2^{4-j}
    for i, j in combinations(range(N + 1), 2):
        TG = tangent_G(t, i, j)
        Ew = E_weights(t, i, j, degs)
        base = prod(Ew) / prod(TG)
        g = -(t[i] + t[j])
        pts = [(i, j), (j, i)]
        for a, b in pts:
            xi = -t[a]
            Trel = t[b] - t[a]
            # q^*T_X: c = (1 + xi)^{N+1} / prod (1 + d xi): as a virtual sum of line bundles of weight xi (N+1 copies)
            # minus line bundles of weights d*xi
            c3 = chern_series([xi] * (N + 1), [d * xi for d in degs] + [Trel], 3)
            tr_gamma += base / Trel * g ** (m - 2) * c3
        for (a1, b1), (a2, b2) in product(pts, pts):
            x1, x2 = -t[a1], -t[a2]
            T1, T2 = t[b1] - t[a1], t[b2] - t[a2]
            for jj in range(5):
                lam[jj] += base / (T1 * T2) * g ** (m - 2) * x1 ** jj * x2 ** (4 - jj)
    lam = [x / deg for x in lam]
    hn = middle_hodge(N, degs)
    bprim = hn[1] + hn[2] + hn[3] + (hn[0] + hn[4]) - 1 if False else sum(hn) - 1
    c = (sum(lam) - tr_gamma) / bprim
    return {"m": m, "trace": tr_gamma, "lambda": lam, "bprim": bprim, "c": c}


def main():
    ok = True
    rows = [(5, [3]), (5, [4]), (5, [5]), (6, [2, 3]), (6, [2, 4]), (6, [3, 3]), (7, [2, 2, 2]), (7, [2, 2, 3]),
            (8, [2, 2, 2, 2]), (5, [2]), (6, [2, 2])]
    print("%-14s %-3s %-6s %-14s %-40s %-6s %s" % ("type", "m", "b_prim", "Gamma.Delta", "lambda_0..lambda_4", "c", "prod d!"))
    for N, degs in rows:
        r = constants(N, degs)
        if degs == [3]:
            ok &= r["c"] == 6 and r["bprim"] == 22
        fact = 1
        for d in degs:
            for k in range(2, d + 1):
                fact *= k
        r["fact"] = fact
        ok &= r["c"] == fact
        print("%-14s %-3d %-6d %-14s %-40s %-6s %d" % (str(tuple(degs)), r["m"], r["bprim"], r["trace"],
                                                  str([str(x) for x in r["lambda"]]), r["c"], r["fact"]))
    print()
    print("FANO CONSTANTS:", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
