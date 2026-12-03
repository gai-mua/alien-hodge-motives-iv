"""Discriminant group of the lattice of the 405 planes of the Fermat cubic fourfold (characteristic 7), and of the lattice
spanned by the planes together with h^2 (AHM IV, section on Fermat fourfolds).

  python -B fermat_cubic_snf.py
"""
import random

import numpy as np
import sympy
from sympy.matrices.normalforms import smith_normal_form

import fermat_cubic_planes as fc
import hermitian_planes as hp


def main():
    F = fc.Field(7)
    P = fc.planes(F)
    G = fc.gram(F, P)
    r = hp.rank_mod(G)
    sub = hp.independent_subset(G, r)
    Gs = sympy.Matrix(G[np.ix_(sub, sub)].tolist())
    C = Gs.inv() * sympy.Matrix(G[sub, :].tolist())
    den = sympy.ilcm(*[sympy.fraction(x)[1] for x in C])
    Ci = (C * den).applyfunc(int)
    from sympy.matrices.normalforms import hermite_normal_form
    H = hermite_normal_form(Ci)
    Bm = H[:, :r] / den
    Gram = Bm.T * Gs * Bm
    S = smith_normal_form(Gram, domain=sympy.ZZ)
    inv = [abs(S[i, i]) for i in range(r) if abs(S[i, i]) != 1]
    print("rank %d, det %s, discriminant group %s" % (r, Gram.det(), " x ".join("Z/%d" % a for a in inv)))
    # h^2 in the basis: h^2 . P = 1 for every plane; coordinates y with Gram y = (1,...,1) in the basis
    h = Gram.inv() * sympy.Matrix([sum(1 for _ in [0]) * 1 for _ in range(r)])
    # check: h^2 . h^2 should be 3
    print("h^2 . h^2 computed from the planes:", (h.T * Gram * h)[0, 0], "; h^2 in the lattice of planes:",
          all(x.q == 1 for x in h))


if __name__ == "__main__":
    main()
