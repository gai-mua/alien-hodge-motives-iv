"""Sign tensor-power law (route I of WEIL-BREAKTHROUGH-ASSESSMENT.md).

For a nondegenerate real quadratic form Q of rank n with negative index s, the k-th Kronecker power has
negative index s_k = (n^k - (n-2s)^k)/2.  Hence s_k/n^k -> 1/2 if 1 <= s <= n-1, and s_k = 0 if s = 0:
a 0-or-1/2 law.  We check the closed formula against numerical eigenvalues, and check the
threshold (n^k + (n-2)^k)/2 for a positive-definite subspace that forces s = 0.

Exactness: (U^T D U)^{(x)k} = (U^{(x)k})^T D^{(x)k} U^{(x)k}, so by Sylvester the inertia of the k-th power is
that of D^{(x)k}, whose diagonal has (n^k - (n-2s)^k)/2 negative entries.  The numerics below are a self-test.
"""
import itertools
import numpy as np

rng = np.random.default_rng(20261201)


def form(n, s):
    D = np.diag([1.0] * (n - s) + [-1.0] * s)
    # well-conditioned congruence (orthogonal times a mild diagonal); inertia is congruence-invariant
    U, _ = np.linalg.qr(rng.normal(size=(n, n)))
    U = U @ np.diag(rng.uniform(0.5, 2.0, size=n))
    return U.T @ D @ U


def neg_index(M):
    ev = np.linalg.eigvalsh((M + M.T) / 2)
    return int(np.sum(ev < -1e-9)), int(np.sum(np.abs(ev) <= 1e-9))


bad = 0
rows = []
for n, s, k in itertools.product((2, 3, 4, 5, 6), range(0, 7), (1, 2, 3)):
    if s > n or n ** k > 300:
        continue
    Q = form(n, s)
    M = Q
    for _ in range(k - 1):
        M = np.kron(M, Q)
    sk, z = neg_index(M)
    pred = (n ** k - (n - 2 * s) ** k) // 2
    ok = (sk == pred and z == 0)
    bad += (not ok)
    rows.append((n, s, k, sk, pred, ok))

print("closed formula s_k = (n^k-(n-2s)^k)/2 : %d cases, %d mismatches" % (len(rows), bad))
print()
print("0-or-1/2 law: s_k / n^k for n = 6")
for s in (0, 1, 2, 3):
    print("  s = %d :" % s, ["%.4f" % (((6 ** k - (6 - 2 * s) ** k) / 2) / 6 ** k) for k in (1, 2, 4, 8, 16, 32)])
print()
print("threshold for HSC via a positive-definite subspace of the k-th tensor power (n = 6, odd k;")
print("for even k a negative definite form becomes positive definite, see AmplificationLaw.even_exception)")
for k in (1, 3, 5, 9, 17):
    T = (6 ** k + 4 ** k) / 2
    print("  k = %2d : need dim W > %.6g of %d  (ratio %.4f)" % (k, T, 6 ** k, T / 6 ** k))
