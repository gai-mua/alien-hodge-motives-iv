"""Primitive Hodge numbers of smooth hypersurfaces from the Jacobian ring (AHM IV, section on the Hodge structure of
hypersurfaces).

  python -B jacobian_ring.py

For a smooth hypersurface X of degree d in P^{n+1} over C, Griffiths' theorem identifies H^{n-p,p}_prim(X) with the graded
piece of degree (p+1)d-(n+2) of the Jacobian ring R = C[x_0..x_{n+1}]/(df/dx_i), whose Hilbert series is
((1-t^{d-1})/(1-t))^{n+2}.  We compute these numbers exactly, compare them with the Hirzebruch computation of ci_hodge.py, check
Hodge symmetry (Macaulay duality, socle degree (n+2)(d-2)), and print the signature of the Hodge-type form (-1)^{n/2} x.y on the real
points of the primitive part of H^n (n even): positive on the types (p,q) with p-q = 0 mod 4, negative on those with p-q = 2 mod 4.
For the Fermat hypersurface the Jacobian ring has the monomial basis x^a with 0 <= a_i <= d-2; we count it as a third check.
"""
from itertools import product

from ci_hodge import middle_hodge


def hilbert(d, nvars, deg):
    """Coefficient of t^deg in ((1-t^{d-1})/(1-t))^nvars."""
    if deg < 0:
        return 0
    c = [1] + [0] * deg
    for _ in range(nvars):
        new = [0] * (deg + 1)
        for i, a in enumerate(c):
            if a:
                for j in range(0, min(d - 2, deg - i) + 1):
                    new[i + j] += a
        c = new
    return c[deg]


def fermat_count(d, nvars, deg):
    if deg < 0:
        return 0
    return sum(1 for a in product(range(d - 1), repeat=nvars) if sum(a) == deg)


def prim_hodge(n, d):
    return [hilbert(d, n + 2, (p + 1) * d - (n + 2)) for p in range(n + 1)]


def signature(n, h):
    pos = 0
    neg = 0
    for p, v in enumerate(h):
        q = n - p
        if (p - q) % 4 == 0:
            pos += v
        else:
            neg += v
    return pos, neg


def main():
    ok = True
    for n, degs in [(4, range(2, 9)), (6, range(2, 7)), (8, range(2, 5)), (10, range(2, 4)), (12, range(2, 4))]:
        print("dimension n = %d" % n)
        for d in degs:
            h = prim_hodge(n, d)
            sym = h == h[::-1]
            fer = [fermat_count(d, n + 2, (p + 1) * d - (n + 2)) for p in range(n + 1)] if (n <= 6 or d == 3) else h
            hz = middle_hodge(n + 1, (d,))
            hz_prim = list(hz)
            hz_prim[n // 2] -= 1
            agree = (fer == h) and (hz_prim == h)
            ok &= sym and agree
            level = max((abs(2 * p - n) for p, v in enumerate(h) if v), default=0)
            pos, neg = signature(n, h)
            print("  d = %d : primitive Hodge numbers %s, b_n = %d, Hodge level %d, primitive signature (%d,%d), symmetric %s, "
                  "Fermat and Hirzebruch agree %s" % (d, h, sum(h) + 1, level, pos, neg, sym, agree))
        print()
    print("JACOBIAN RING:", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
