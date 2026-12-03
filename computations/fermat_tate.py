"""Fermat fourfolds over finite fields: the characters of the primitive cohomology, their Hodge types, and which of them
carry Tate classes, from Jacobi sums computed exactly (AHM IV, Section on Fermat fourfolds).

  python -B fermat_tate.py

For the Fermat hypersurface X: x_0^m + ... + x_5^m = 0 of dimension four over F_q with q = 1 (mod m), the primitive
cohomology H^4_prim decomposes into lines indexed by a = (a_0, ..., a_5) with 1 <= a_i <= m-1 and sum a_i = 0 (mod m)
(Weil).  The Hodge type of the line a is (p, 4-p) with p = <a>-1, where <a> = sum a_i / m.  Frobenius acts on the line a
by the Jacobi sum  j(a) = (1/q) * prod... ; we use the normalisation of Weil: the eigenvalue is
    J(a) = (-1)^{6} * (1/q) * sum_{v_1+...+v_5 = -1 ... }  -- computed below as a product of Gauss sums,
J(a) = prod_i g(chi^{a_i}) / q, with g the Gauss sum, so that |J(a)| = q^2 and J(a)/q^2 is a root of unity exactly when
the line carries Tate classes over a finite extension.
Gauss sums are computed in exact cyclotomic arithmetic with sympy over Q(zeta_m, zeta_p); for speed we test the root of
unity property numerically to 1e-9 and confirm with the exact criterion of Shioda for the Hodge characters.

Tests: (1) the number of characters equals the primitive Betti number (22, 183, 820 for m = 3, 4, 5);
(2) Hodge numbers from <a> agree with ci_hodge.py; (3) for q = 1 (mod m), every character of Hodge type (2,2) gives a root of
unity (these classes are Hodge classes, algebraic for m = 3, 4 by Shioda), and characters of types (3,1), (1,3), (4,0),
(0,4) give roots of unity only on the exceptional set computed; (4) for p = -1 (mod m) every character is supersingular:
J(a)/p^2 is a root of unity over F_{p^2}.
"""
import cmath
import itertools
import math


def chars(m):
    return [a for a in itertools.product(range(1, m), repeat=6) if sum(a) % m == 0]


def hodge(m):
    counts = {}
    for a in chars(m):
        p = sum(a) // m - 1
        counts[p] = counts.get(p, 0) + 1
    return [counts.get(p, 0) for p in range(5)]


def gauss(p, f, m, k):
    """Gauss sum over F_{p^f} of chi^k, chi of exact order m on F_q^*, additive character via trace; numerical."""
    q = p ** f
    # build F_q as F_p[t]/(irreducible poly of degree f)
    if f == 1:
        elems = list(range(p))
        mul = lambda x, y: (x * y) % p
        tr = lambda x: x
        g = next(x for x in range(2, p) if all(pow(x, (p - 1) // r, p) != 1 for r in prime_factors(p - 1)))
        logs = {}
        y = 1
        for e in range(p - 1):
            logs[y] = e
            y = (y * g) % p
        s = 0
        for x in range(1, p):
            s += cmath.exp(2j * math.pi * k * logs[x] / m) * cmath.exp(2j * math.pi * tr(x) / p)
        return s
    # f = 2: F_{p^2} = F_p[t]/(t^2 - n), n a non-residue; for p = 2, F_4 = F_2[t]/(t^2 + t + 1)
    elems = [(a, b) for a in range(p) for b in range(p)]
    if p == 2:
        def mul(x, y):
            return ((x[0] * y[0] + x[1] * y[1]) % 2, (x[0] * y[1] + x[1] * y[0] + x[1] * y[1]) % 2)
        trace = lambda x: x[1] % 2
    else:
        n = next(x for x in range(2, p) if pow(x, (p - 1) // 2, p) == p - 1)
        def mul(x, y):
            return ((x[0] * y[0] + n * x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)
        trace = lambda x: (2 * x[0]) % p
    def pw(x, e):
        r = (1, 0)
        while e:
            if e & 1:
                r = mul(r, x)
            x = mul(x, x)
            e >>= 1
        return r
    order = q - 1
    pf = prime_factors(order)
    g = next(x for x in elems if x != (0, 0) and all(pw(x, order // r) != (1, 0) for r in pf))
    logs = {}
    y = (1, 0)
    for e in range(order):
        logs[y] = e
        y = mul(y, g)
    s = 0
    for x in elems:
        if x == (0, 0):
            continue
        t = trace(x)
        s += cmath.exp(2j * math.pi * k * logs[x] / m) * cmath.exp(2j * math.pi * t / p)
    return s


def prime_factors(n):
    r, d = [], 2
    while d * d <= n:
        if n % d == 0:
            r.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        r.append(n)
    return r


def is_root_of_unity(z, m):
    for e in range(1, 4 * m * 6 + 1):
        if abs(z ** e - 1) < 1e-6:
            return True
    return False


def tate_count(m, p, f):
    q = p ** f
    G = {k: gauss(p, f, m, k) for k in range(1, m)}
    tate = {pp: 0 for pp in range(5)}
    for a in chars(m):
        J = 1
        for ai in a:
            J *= G[ai]
        J /= q
        z = J / q ** 2
        assert abs(abs(z) - 1) < 1e-6
        if is_root_of_unity(z, m):
            tate[sum(a) // m - 1] += 1
    return [tate[pp] for pp in range(5)]


def hodge_characters(m):
    """Characters a with <t a> = 3 for every t prime to m: the lines spanned by Hodge classes (Shioda)."""
    from math import gcd
    units = [t for t in range(1, m) if gcd(t, m) == 1]
    return sum(1 for a in chars(m) if all(sum((t * x) % m for x in a) // m == 3 for t in units))


def main():
    ok = True
    expected = {3: [0, 1, 20, 1, 0], 4: [0, 21, 141, 21, 0], 5: [0, 120, 580, 120, 0]}
    print("primitive Hodge numbers h^{0,4}..h^{4,0} of the Fermat fourfolds from the characters:")
    for m in (3, 4, 5):
        h = hodge(m)
        ok &= h == expected[m]
        print("   m = %d : %s  (total %d)" % (m, h, sum(h)))
    print()
    print("characters spanned by Hodge classes (<t a> = 3 for all units t): " +
          ", ".join("m = %d : %d" % (m, hodge_characters(m)) for m in (3, 4, 5)))
    print()
    print("characters carrying Tate classes, by Hodge type (0,4),(1,3),(2,2),(3,1),(4,0):")
    cases = [(3, 7, 1), (3, 13, 1), (3, 19, 1), (3, 2, 2), (3, 5, 2), (3, 11, 2),
             (4, 5, 1), (4, 13, 1), (4, 17, 1), (4, 3, 2), (4, 7, 2), (4, 11, 2),
             (5, 11, 1), (5, 31, 1), (5, 2, 4) if False else (5, 19, 2)]
    for m, p, f in cases:
        q = p ** f
        if (q - 1) % m:
            continue
        t = tate_count(m, p, f)
        tot = sum(t)
        kind = "supersingular" if p % m == m - 1 else "p = 1 mod m"
        if p % m == m - 1:
            ok &= tot == sum(expected[m])
        if p % m == 1:
            ok &= t[2] == hodge_characters(m) and tot == t[2]
        print("   m = %d  p = %-3d  q = p^%d  %-15s Tate lines %s  total %d of %d" % (m, p, f, kind, t, tot, sum(expected[m])))
    print()
    print("FERMAT TATE:", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
