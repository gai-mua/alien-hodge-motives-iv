"""The lattice spanned by the 891 planes of the Hermitian cubic fourfold over F_4 (the Fermat cubic fourfold in
characteristic 2): a Z-basis, its Gram matrix, the norms of short vectors, the discriminant group, and the odd unimodular
overlattices of index 2 (AHM IV, section on Hermitian fourfolds).

  python -B plane_lattice_q2.py

Uses hermitian_planes.py (same directory) for the planes and the intersection numbers of Lemma (herm-intersections).
Steps:
  1. Gram matrix G (891 x 891) of the planes; rank 23.
  2. A Z-basis of the lattice L spanned by the planes: integer row reduction (Hermite normal form) of the coordinate
     matrix of the planes in a rational basis of 23 independent planes.
  3. LLL reduction of the Gram matrix of the basis (exact rational arithmetic), then enumeration of all vectors of norm
     <= 4 (Fincke-Pohst), giving the first coefficients of the theta series.
  4. The discriminant group L^dual / L (order 4) and its discriminant form; the overlattices L' of index 2 with L' integral
     and odd; their minimal norms.  An odd unimodular lattice of rank 23 and minimal norm 3 is unique up to isometry:
     the shorter Leech lattice O_23 (Conway--Sloane, SPLAG ch. 19, Table 16.7).
"""
import random
from fractions import Fraction
from math import isqrt

import numpy as np
import sympy

import hermitian_planes as hp


def basis_from_gram(G, r):
    sub = hp.independent_subset(G, r)
    Gs = sympy.Matrix(G[np.ix_(sub, sub)].tolist())
    C = Gs.inv() * sympy.Matrix(G[sub, :].tolist())         # r x n coordinates of all planes in the basis 'sub'
    den = sympy.ilcm(*[sympy.fraction(x)[1] for x in C])
    Ci = (C * den).applyfunc(int)
    from sympy.matrices.normalforms import hermite_normal_form
    H = hermite_normal_form(Ci)                              # columns span the coordinate lattice (times den)
    B = H[:, :r] / den                                       # r x r: basis vectors (columns) in the coordinates of 'sub'
    Gram = B.T * Gs * B
    return Gram, sub, B


def lll_gram(Gram, delta=Fraction(3, 4)):
    """LLL reduction of a positive definite Gram matrix (exact), returning the reduced Gram matrix."""
    n = Gram.shape[0]
    Gm = [[Fraction(int(Gram[i, j])) for j in range(n)] for i in range(n)]
    T = [[1 if i == j else 0 for j in range(n)] for i in range(n)]   # rows: new basis in terms of old

    def inner(u, v):
        return sum(u[i] * sum(Gm[i][j] * v[j] for j in range(n) if v[j]) for i in range(n) if u[i])

    def gso(T):
        mu = [[Fraction(0)] * n for _ in range(n)]
        Bn = [Fraction(0)] * n
        for i in range(n):
            for j in range(i):
                mu[i][j] = (inner(T[i], T[j]) - sum(mu[j][k] * mu[i][k] * Bn[k] for k in range(j))) / Bn[j]
            Bn[i] = inner(T[i], T[i]) - sum(mu[i][k] ** 2 * Bn[k] for k in range(i))
        return mu, Bn
    k = 1
    mu, Bn = gso(T)
    while k < n:
        for j in range(k - 1, -1, -1):
            q = round(mu[k][j])
            if q:
                T[k] = [a - q * b for a, b in zip(T[k], T[j])]
                mu, Bn = gso(T)
        if Bn[k] >= (delta - mu[k][k - 1] ** 2) * Bn[k - 1]:
            k += 1
        else:
            T[k], T[k - 1] = T[k - 1], T[k]
            mu, Bn = gso(T)
            k = max(k - 1, 1)
    R = [[int(inner(T[i], T[j])) for j in range(n)] for i in range(n)]
    return np.array(R, dtype=object), T


def short_vectors(Gr, bound):
    """All nonzero integer vectors x (up to sign) with x^T Gr x <= bound, by Fincke-Pohst on the Cholesky data (floats with a
    margin; each candidate is verified exactly)."""
    n = Gr.shape[0]
    A = np.array(Gr, dtype=float)
    L = np.linalg.cholesky(A)          # A = L L^T
    Q = np.zeros((n, n))
    # q_ii = L_ii^2, q_ij = L_ji / L_ii   (upper-triangular form x^T A x = sum_i q_ii (x_i + sum_{j>i} q_ij x_j)^2)
    U = L.T                            # A = U^T U, U upper triangular
    for i in range(n):
        Q[i, i] = U[i, i] ** 2
        for j in range(i + 1, n):
            Q[i, j] = U[i, j] / U[i, i]
    res = []
    x = [0] * n
    eps = 1e-7

    def rec(i, remaining):
        c = -sum(Q[i, j] * x[j] for j in range(i + 1, n))
        r = (max(remaining, 0) / Q[i, i]) ** 0.5
        lo, hi = int(np.ceil(c - r - eps)), int(np.floor(c + r + eps))
        for v in range(lo, hi + 1):
            x[i] = v
            t = remaining - Q[i, i] * (v - c) ** 2
            if t < -eps:
                continue
            if i == 0:
                if any(x):
                    vec = list(x)
                    val = sum(vec[a] * sum(int(Gr[a, b]) * vec[b] for b in range(n)) for a in range(n))
                    if 0 < val <= bound:
                        res.append((val, tuple(vec)))
            else:
                rec(i - 1, t)
        x[i] = 0
    rec(n - 1, bound + eps)
    # keep one of +-v
    seen = set()
    out = []
    for val, v in res:
        key = max(v, tuple(-a for a in v))
        if key not in seen:
            seen.add(key)
            out.append((val, key))
    return out


def main():
    rng = random.Random(1)
    geo = hp.Geometry(2)
    pts = geo.isotropic_points()
    planes = geo.all_planes(pts)
    G = hp.gram_of(planes, geo, 3)
    r = hp.rank_mod(G)
    Gram, sub, B = basis_from_gram(G, r)
    det = Gram.det()
    print("rank %d, determinant of the plane lattice %s" % (r, det))
    Gr, T = lll_gram(Gram)
    print("LLL-reduced Gram matrix: diagonal", [int(Gr[i, i]) for i in range(r)])
    sv = short_vectors(Gr, 4)
    counts = {}
    for val, v in sv:
        counts[val] = counts.get(val, 0) + 2
    print("theta series of the plane lattice: 1 + " + " + ".join("%d q^%d" % (counts.get(k, 0), k) for k in range(1, 5)))
    # discriminant group: L^dual = Gr^{-1} Z^r ; L^dual/L of order det
    Gm = sympy.Matrix(Gr.tolist())
    Ginv = Gm.inv()
    # Smith normal form of Gr gives the structure of L^dual/L
    from sympy.matrices.normalforms import smith_normal_form
    S = smith_normal_form(Gm, domain=sympy.ZZ)
    inv = [abs(S[i, i]) for i in range(r) if abs(S[i, i]) != 1]
    print("discriminant group L^dual/L:", " x ".join("Z/%d" % a for a in inv) if inv else "trivial")
    # glue vectors: classes y in L^dual/L of order 2 with y.y integral (norm of an overlattice vector)
    # enumerate L^dual/L via columns of Ginv modulo Z^r
    reps = []
    cols = [Ginv[:, j] for j in range(r)]
    # generators of the discriminant group: the images of the columns; enumerate all combinations of order dividing det
    from itertools import product
    gens = []
    for c in cols:
        v = tuple(x - sympy.floor(x) for x in c)
        if any(v) and v not in gens:
            gens.append(v)
    group = {tuple([0] * r)}
    frontier = [tuple([0] * r)]
    while frontier:
        new = []
        for a in frontier:
            for g in gens:
                s = tuple((x + y) - sympy.floor(x + y) for x, y in zip(a, g))
                if s not in group:
                    group.add(s)
                    new.append(s)
        frontier = new
    print("order of L^dual/L by enumeration:", len(group))
    over = []
    for y in group:
        if not any(y):
            continue
        yv = sympy.Matrix(y)
        n2 = (yv.T * Gm * yv)[0, 0]
        twice = tuple((2 * x) - sympy.floor(2 * x) for x in y)
        if not any(twice) and n2.q == 1:
            over.append((y, n2))
    print("index-2 integral overlattices: %d ; norms of glue vectors mod 2:" % len(over), [int(n2) % 2 for y, n2 in over])
    for y, n2 in over:
        # Gram of the overlattice: basis = basis of L with one vector replaced by the glue vector
        yv = sympy.Matrix(y)
        # find a coordinate with denominator 2 to replace
        idx = next(i for i, x in enumerate(y) if x != 0)
        Bm = sympy.eye(r)
        Bm[:, idx] = yv
        G2 = Bm.T * Gm * Bm
        G2i = np.array(G2.applyfunc(int).tolist(), dtype=object)
        d2 = G2.det()
        odd = any(int(G2[i, i]) % 2 for i in range(r))
        G2r, _ = lll_gram(sympy.Matrix(G2i.tolist()))
        sv2 = short_vectors(G2r, 3)
        c2 = {}
        for val, v in sv2:
            c2[val] = c2.get(val, 0) + 2
        print("   overlattice: det %s, %s, vectors of norm 1, 2, 3: %d, %d, %d" % (d2, "odd" if odd else "even",
              c2.get(1, 0), c2.get(2, 0), c2.get(3, 0)))
    print()
    print("PLANE LATTICE Q2: done")


if __name__ == "__main__":
    main()
