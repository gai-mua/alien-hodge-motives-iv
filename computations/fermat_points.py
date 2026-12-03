"""Points of Fermat fourfolds over finite fields and the trace of Frobenius on H^4_prim(2) (AHM IV, Proposition
prop:fermat-frobenius and Table tab:fermat-points).

  python -B fermat_points.py

For the Fermat fourfold Phi_m: x_0^m + ... + x_5^m = 0 over F_Q, the number of affine solutions is the value at 0 of the 6-fold
additive convolution of the distribution D(v) = #{x in F_Q : x^m = v}; the number of projective points is (A - 1)/(Q - 1).
By the Lefschetz trace formula and the cohomology of a hypersurface (H^odd = 0, H^{2j} = Q_l h^j for j != 2),
  #Phi_m(F_Q) = 1 + Q + Q^2 + Q^3 + Q^4 + Q^2 t,   t = trace of Frobenius on H^4_prim(2).
We print t and compare it with dim H^4_prim = b_4 - 1. By Deligne's theorem the eigenvalues on H^4_prim(2) have absolute value 1,
so t = b_4 - 1 forces every eigenvalue to be 1.
The fields F_Q = F_p[T]/(f) are built from an irreducible polynomial found by search.
"""
from fractions import Fraction
from itertools import product


def irreducible(p, k):
    """A monic irreducible polynomial of degree k over F_p (coefficients c_0..c_{k-1}), by search."""
    if k == 1:
        return []
    for cs in product(range(p), repeat=k):
        f = list(cs) + [1]
        if f[0] == 0:
            continue
        # no roots and, for k <= 4, no quadratic factor: test by checking x^(p^j) != x mod f for j < k with j | k
        if is_irreducible(f, p, k):
            return list(cs)
    raise ValueError


def polymulmod(a, b, f, p):
    k = len(f) - 1
    r = [0] * (2 * k)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % p
    for d in range(len(r) - 1, k - 1, -1):
        c = r[d]
        if c:
            for j in range(k + 1):
                r[d - k + j] = (r[d - k + j] - c * f[j]) % p
    return r[:k]


def polypow(a, e, f, p):
    k = len(f) - 1
    res = [1] + [0] * (k - 1)
    while e:
        if e & 1:
            res = polymulmod(res, a, f, p)
        a = polymulmod(a, a, f, p)
        e >>= 1
    return res


def is_irreducible(f, p, k):
    # Rabin's test: x^(p^k) = x mod f, and gcd(x^(p^(k/q)) - x, f) = 1 for prime q | k (checked via inequality for k prime-power small)
    x = [0, 1] + [0] * (k - 2)
    if polypow(x, p ** k, f, p) != x:
        return False
    for q in [q for q in range(2, k + 1) if k % q == 0 and all(q % r for r in range(2, q))]:
        y = polypow(x, p ** (k // q), f, p)
        diff = [(a - b) % p for a, b in zip(y, x)]
        if gcd_is_one(diff, f, p) is False:
            return False
    return True


def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def gcd_is_one(a, f, p):
    a, b = trim(a), trim(f)
    while a:
        # b mod a
        while len(b) >= len(a) and b:
            c = b[-1] * pow(a[-1], p - 2, p) % p
            s = len(b) - len(a)
            for j in range(len(a)):
                b[s + j] = (b[s + j] - c * a[j]) % p
            b = trim(b)
        a, b = b, a
    return len(b) == 1


def field(p, k):
    f = irreducible(p, k) + [1] if k > 1 else [0, 1]
    Q = p ** k
    elems = list(product(range(p), repeat=k))
    index = {e: i for i, e in enumerate(elems)}
    return Q, elems, index, f


def mpow_table(p, k, m):
    Q, elems, index, f = field(p, k)
    D = [0] * Q
    for e in elems:
        v = polypow(list(e), m, f, p) if k > 1 else [pow(e[0], m, p)]
        D[index[tuple(v)]] += 1
    return Q, elems, index, D


def count(m, p, k):
    Q, elems, index, D = mpow_table(p, k, m)
    add = [[index[tuple((a + b) % p for a, b in zip(e1, e2))] for e2 in elems] for e1 in elems]
    conv = D[:]
    for _ in range(5):
        new = [0] * Q
        for i, a in enumerate(conv):
            if a:
                row = add[i]
                for j, b in enumerate(D):
                    if b:
                        new[row[j]] += a * b
        conv = new
    A = conv[index[tuple([0] * k)]]
    return Q, (A - 1) // (Q - 1)


B4 = {3: 23, 4: 184, 5: 821, 6: 2606}


def main():
    ok = True
    cases = [(3, 2, 2), (3, 5, 2), (3, 11, 2), (3, 7, 1), (4, 3, 2), (4, 7, 2), (4, 5, 1), (5, 2, 4), (5, 3, 4), (5, 19, 2), (5, 11, 1),
             (6, 5, 2), (6, 11, 2), (6, 7, 1)]
    for m, p, k in cases:
        Q, N = count(m, p, k)
        t = Fraction(N - sum(Q ** j for j in range(5)), Q * Q)
        ss = any(pow(p, nu, m) == m - 1 for nu in range(1, m + 1))
        full = (t == B4[m] - 1)
        if ss and k % 2 == 0 and pow(p, k // 2, m) == m - 1:
            ok &= full
        print("m = %d  Q = %d^%d = %d : #Phi(F_Q) = %d, trace on H^4_prim(2) = %s, b_4 - 1 = %d, %s"
              % (m, p, k, Q, N, str(t), B4[m] - 1, "Frobenius trivial" if full else "not trivial"))
    print()
    print("FERMAT POINTS:", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
