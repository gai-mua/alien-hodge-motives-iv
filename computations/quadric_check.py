"""The comparison operator of the quadric fourfold by Schubert calculus (AHM IV, Example ex:quadric-check).

  python -B quadric_check.py

The smooth quadric fourfold is the Grassmannian G(2,4) of lines in P^3; its lines are the pencils (p, Pi) of lines through a
point p in a plane Pi, so the scheme of lines is the flag variety F = {(p, Pi): p in Pi}, a divisor of bidegree (1,1) in
P^3 x P^3*.  With e1, e2 the hyperplane classes of the two factors, int_F e1^a e2^b = int_{P^3 x P^3*} e1^a e2^b (e1 + e2), and
the Pluecker class of F is g = e1 + e2.  The primitive class x = s2 - s11 of H^4(G(2,4)) has x.x = 2 and alpha(x) = e2 - e1,
alpha(h^2) = g.  We compute int_F g^3 alpha(x)^2 (expected -c x.x = -4 for c = 2) and int_F g^3 alpha(h^2)^2 = lambda_2 h^2.h^2.
"""
import sympy as sp

e1, e2 = sp.symbols("e1 e2")


def integral_F(poly):
    poly = sp.expand(poly * (e1 + e2))
    P = sp.Poly(poly, e1, e2)
    return sum(c for (a, b), c in P.terms() if a == 3 and b == 3)


def main():
    g = e1 + e2
    ax = e2 - e1
    v = integral_F(g ** 3 * ax ** 2)
    w = integral_F(g ** 3 * g ** 2)
    mixed = integral_F(g ** 3 * ax * g)
    print("int_F g^3 alpha(x)^2 =", v, " (x.x = 2, so c =", sp.Rational(-v, 2), ")")
    print("int_F g^3 alpha(h^2)^2 =", w, " (h^2.h^2 = 2, so lambda_2 =", sp.Rational(w, 2), ")")
    print("int_F g^3 alpha(x) alpha(h^2) =", mixed, " (alpha(x) is g-primitive: int g^4 alpha(x) =", integral_F(g ** 4 * ax), ")")
    ok = v == -4 and w == 20 and mixed == 0
    print()
    print("QUADRIC CHECK:", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
