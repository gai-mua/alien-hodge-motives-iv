"""R1-G2 pilot: the amplification law on the fourfold X of Theorem B (AHM II), and the three
neutrality checks of R1-G1.

  python -B tools/amplification_pilot.py

Data (read-only, from AHM II): on X / F_p-bar (p = 3, 5) the codimension-2 Tate classes split as
6 (trivial part) + 4 cuspidal blocks of rank 6.  On a cuspidal block the Hodge-type form is,
up to a positive congruence, the periodic Temperley-Lieb Gram matrix (+1) * G_4(T), T = a_p / p^2.
The script imports the Gram matrix from standard conjectures 2.0/tools/tl_gram.py (read only).
"""
import itertools
import sys
from fractions import Fraction

import numpy as np

sys.path.insert(0, r"F:/OpenSource/12 GAI-MUA Project/standard conjectures 2.0/tools")
import tl_gram  # noqa: E402


def inertia(M, tol=1e-8):
    ev = np.linalg.eigvalsh((M + M.T) / 2)
    scale = max(1.0, float(np.max(np.abs(ev))))
    pos = int(np.sum(ev > tol * scale))
    neg = int(np.sum(ev < -tol * scale))
    return pos, neg, len(ev) - pos - neg


def kron_power(M, k):
    out = M
    for _ in range(k - 1):
        out = np.kron(out, M)
    return out


def exact_gram(T):
    """G_4(T) with exact rational entries, from tl_gram's meanders and loop counts."""
    M = tl_gram.meanders(4)
    return [[Fraction((-2) ** tl_gram.loops(a, b, 4)[0]) * T ** tl_gram.loops(a, b, 4)[1] for b in M] for a in M]


def exact_kron(A, B):
    n, m = len(A), len(B)
    return [[A[i // m][j // m] * B[i % m][j % m] for j in range(n * m)] for i in range(n * m)]


def ldl_positive(A):
    """Exact certificate: plain LDL^T succeeds with all pivots > 0  <=>  A positive definite."""
    A = [row[:] for row in A]
    n = len(A)
    for j in range(n):
        piv = A[j][j]
        if piv <= 0:
            return False, j
        for i in range(j + 1, n):
            if A[i][j] != 0:
                f = A[i][j] / piv
                Ai, Aj = A[i], A[j]
                for c in range(j + 1, n):
                    if Aj[c] != 0:
                        Ai[c] -= f * Aj[c]
    return True, n


def s_k(n, s, k):
    return (n ** k - (n - 2 * s) ** k) // 2


def main():
    ok = True
    print("== 1. Theorem B blocks: G_4(T)^{(x)k}, k = 1, 2, 3 (rank 6, 36, 216)")
    blocks = {"p=3, a=-8": Fraction(-8, 9), "p=3, a=-16": Fraction(-16, 9),
              "p=5, a=6": Fraction(6, 25), "p=5, a=-38": Fraction(-38, 25)}
    for name, T in blocks.items():
        G = exact_gram(T)
        row = []
        P = G
        for k in (1, 2, 3):
            if k > 1:
                P = exact_kron(P, G)
            good, piv = ldl_positive(P)
            row.append("k=%d: %s (%d exact pivots)" % (k, "positive definite" if good else "FAIL", piv))
            ok &= good
        print("  %-12s T = %-7s  %s" % (name, str(T), "; ".join(row)))

    print()
    print("== 2. Controls off the Ramanujan interval: the law s_k = (n^k-(n-2s)^k)/2")
    for T in (2.5, 3.0 + 1.0 / 3.0, 9.0 + 1.0 / 9.0):
        _, G = tl_gram.gram(4, T)
        n = 6
        pos1, s1, _ = inertia(G)
        row = []
        for k in (1, 2, 3):
            pos, neg, zer = inertia(kron_power(G, k))
            row.append((pos, neg, zer, s_k(n, s1, k)))
            ok &= (neg == s_k(n, s1, k) and zer == 0)
        print("  T = %-8.4f  s = %d   (+,-,0, predicted s_k): %s" % (T, s1, row))

    print()
    print("== 3. Thresholds for a block of rank n = 6 (positive directions needed at level k)")
    n = 6
    print("  k = 1           : all %d" % n)
    print("  k = 2 (Rosati)  : > (n-1)^2 + 1 = %d of %d, provided one positive vector exists" % ((n - 1) ** 2 + 1, n * n))
    for k in (3, 5, 7):
        print("  k = %d (odd)     : > (n^k+(n-2)^k)/2 = %d of %d" % (k, (n ** k + (n - 2) ** k) // 2, n ** k))
    print("  supply inside the block: Hecke algebra acts by scalars (dim 1);")
    print("  the Gysin/restriction correspondences generate all of End(L_TL) (dim 36), whose Rosati form is")
    print("  G_4(T) (x) G_4(T)^{-1}: positive exactly when |T| < 2.  No direction is gained for free.")

    print()
    print("== 4. Neutrality checks")
    bad = 0
    for n, s, t, k in itertools.product(range(1, 11), range(0, 11), range(-2, 3), range(1, 8)):
        if s > n or s + 4 * t < 0 or s + 4 * t > n:
            continue
        if (s_k(n, s, k) - s_k(n, s + 4 * t, k)) % 4 != 0:
            bad += 1
    print("  (a) local: s_k mod 4 depends only on s mod 4 : %d violations" % bad)
    ok &= (bad == 0)
    bad = sum(1 for n in range(1, 60) if n > (n - 1) ** 2 + 1)
    print("  (b) commutative: n <= (n-1)^2 + 1 for n = 1..59 : %d violations" % bad)
    ok &= (bad == 0)
    bad = 0
    for n in range(2, 9):
        for s in range(0, n + 1):
            for k in (1, 3, 5):
                pk = n ** k - s_k(n, s, k)
                crit = 2 * pk > n ** k + (n - 2) ** k
                if crit != (s == 0):
                    bad += 1
    print("  (c) odd-k criterion  2 p_k > n^k + (n-2)^k  <=>  s = 0 : %d violations" % bad)
    ok &= (bad == 0)
    bad = sum(1 for n in range(1, 9) for k in (2, 4, 6) if s_k(n, n, k) != 0)
    print("  (d) even-k exception: s = n gives s_k = 0 for even k : %d violations of the exception" % bad)
    ok &= (bad == 0)

    print()
    print("R1 PILOT:", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
