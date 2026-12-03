"""Gram coefficients of Tian-Xiao (Duke 2019, Sec. 3.2 / Thm 4.3) for r = 1, plus a self-test
against the r = g/2 machinery of tools/tl_gram.py (read-only).

r = 1 layer: the classes are the single arcs (i -> i + s), s odd, one per arc; every other node
carries a semi-line (a semi-line is the arc i -> i).  The walk of tl_gram.loops then gives

    <Gys_a, Gys_b> = (-2)            if a = b        (one contractible component),
                   = T               if a ~ b        (one component winding round C_g),
                   = T^{c}           otherwise       (c = number of components, one per arc),

where a ~ b means the two classes are "the same arc" up to the reflection that reverses the
direction of the walk.  In particular

    r = 1, g = 2 :   [[-2, T], [T, -2]]                     (= TX Example 1.8(1): the Hilbert surface)
    r = 1, g = 3 :   [[-2, T, T], [T, -2, T], [T, T, -2]]    (matches TX Example 1.8(2) apex),
    r = 1, any g :   the Gram matrix is negative definite on |T| < 2 times the trivial diagonal.

Usage:  python -B semi_meander_gram.py
"""
import sys

sys.path.insert(0, r"F:/OpenSource/12 GAI-MUA Project/standard conjectures 2.0/tools")
import tl_gram  # noqa: E402


def arcs_r1(g):
    """r = 1 arcs as tl_gram-style signed arrays: a[i] = s means the arc i -> i+s; others 0."""
    out = []
    for i in range(g):
        for s in range(1, g, 2):
            j = (i + s) % g
            sig = [0] * g
            sig[i] = s
            sig[j] = -s
            out.append(tuple(sig))
    # canonical form under i -> -i, drop duplicates (an arc and its mirror image give the same class)
    canon = set()
    for sig in out:
        rev = tuple(-x for x in reversed(sig))
        canon.add(min(sig, rev))
    return sorted(canon)


def loops(a, b, g):
    """tl_gram.loops verbatim: m0 = contractible components, mT = components winding once."""
    seen = set()
    m0 = mT = 0
    for x0 in range(g):
        if x0 in seen:
            continue
        x = x0
        while True:
            seen.add(x % g)
            x = x + a[x % g]
            seen.add(x % g)
            x = x + b[x % g]
            if x % g == x0:
                break
        if x == x0:
            m0 += 1
        else:
            mT += 1
    return m0, mT


def gram_r1(g, T="T"):
    A = arcs_r1(g)
    n = len(A)
    M = [[None] * n for _ in range(n)]
    for u in range(n):
        for v in range(n):
            m0, mT = loops(A[u], A[v], g)
            M[u][v] = ("-2" if m0 == 1 and mT == 0 else
                       ("T" if m0 == 0 and mT == 1 else
                        ("T^%d" % mT if m0 == 0 else "(-2)^%d*T^%d" % (m0, mT))))
    return A, M


def selftest():
    ok = True
    # 1. loops() agrees with tl_gram.loops on the r = g/2 meanders
    for g in (2, 4, 6):
        M = tl_gram.meanders(g)
        bad = sum(1 for a in M for b in M if loops(a, b, g) != tl_gram.loops(a, b, g))
        ok &= (bad == 0)
        print("r = g/2, g = %d : %d classes, %d loop mismatches with tl_gram" % (g, len(M), bad))
    # 2. r = 1 matrices
    for g in (2, 3, 4, 5):
        A, M = gram_r1(g)
        print("r = 1, g = %d : %d classes, entries:" % (g, len(A)))
        for row in M:
            print("   ", row)
    return ok


if __name__ == "__main__":
    ok = selftest()
    print("SELFTEST:", "PASS" if ok else "FAIL")
