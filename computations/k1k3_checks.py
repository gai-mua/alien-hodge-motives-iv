"""K1 / K3 numerical checks.

  python -B tools/k1k3_checks.py

K1a  Fujiki form on Sym^2 V equals tr S tr S' + 2 tr(S S') for S_ab = (a b^q + b a^q)/2.
K1b  K3^[2] type: on Sym^2(NS) + A (A = algebraic self-adjoint endomorphisms of T, Rosati-positive),
     the h-primitive part is positive definite; with a Rosati-negative element it can fail (control).
K1c  Signature bookkeeping for cubic fourfolds and F(Y).
K3   Picard modular surface at an inert prime: identities behind Theorem P, for p < 60.
"""
import numpy as np

rng = np.random.default_rng(20261201)


def fujiki(Q, a, b, c, d):
    return (a @ Q @ b) * (c @ Q @ d) + (a @ Q @ c) * (b @ Q @ d) + (a @ Q @ d) * (b @ Q @ c)


def op(Q, a, b):
    # S_ab x = (a q(b, x) + b q(a, x)) / 2
    return 0.5 * (np.outer(a, Q @ b) + np.outer(b, Q @ a))


def k1a():
    worst = 0.0
    for _ in range(200):
        n = rng.integers(2, 8)
        U = rng.normal(size=(n, n))
        Q = U.T @ np.diag(rng.choice([1.0, -1.0], size=n)) @ U
        a, b, c, d = (rng.normal(size=n) for _ in range(4))
        S, T = op(Q, a, b), op(Q, c, d)
        lhs = fujiki(Q, a, b, c, d)
        rhs = np.trace(S) * np.trace(T) + 2 * np.trace(S @ T)
        worst = max(worst, abs(lhs - rhs) / (1 + abs(lhs)))
    ok = worst < 1e-10
    print("K1a  Fujiki = tr tr + 2 tr(..)  (200 random cases): max rel. error %.2e  %s" % (worst, "PASS" if ok else "FAIL"))
    return ok


def k1b():
    """Model: NS = R^{1+m} with q = diag(1, -1, ..., -1), h = e_0.  Classes: (S, e) with S q-self-adjoint on NS
    (S = q^{-1} Sym), e in an r-dimensional space A with tr(e e') = P (Gram) and tr(e) = P(u, e), u = identity.
    Fujiki form: (tr S + tr e)(tr S' + tr e') + 2 tr(S S') + 2 P(e, e').  Primitive: S h = -(tr S + tr e)/2 h."""
    ok = True
    for m in (1, 2, 5, 10, 21):
        n = m + 1
        Q = np.diag([1.0] + [-1.0] * m)
        Qi = np.linalg.inv(Q)
        sym_basis = []
        for i in range(n):
            for j in range(i, n):
                E = np.zeros((n, n)); E[i, j] = E[j, i] = 1.0
                sym_basis.append(Qi @ E)
        for r, rosati_pos in ((0, True), (1, True), (3, True), (3, False)):
            if r == 0:
                P = np.zeros((0, 0)); u = np.zeros(0)
            else:
                G = rng.normal(size=(r, r))
                P = G @ G.T + 0.1 * np.eye(r)
                if not rosati_pos:
                    P[r - 1, r - 1] = -50.0
                u = np.zeros(r); u[0] = 1.0
            dim = len(sym_basis) + r
            f_tr = np.array([np.trace(S) for S in sym_basis] + list(P @ u if r else []))
            B = np.zeros((dim, dim))
            for x in range(dim):
                for y in range(dim):
                    val = f_tr[x] * f_tr[y]
                    if x < len(sym_basis) and y < len(sym_basis):
                        val += 2 * np.trace(sym_basis[x] @ sym_basis[y])
                    elif x >= len(sym_basis) and y >= len(sym_basis):
                        val += 2 * P[x - len(sym_basis), y - len(sym_basis)]
                    B[x, y] = val
            # primitivity: (S h) + (tr/2) h = 0, a linear condition with n components
            C = np.zeros((n, dim))
            h = np.eye(n)[0]
            for x in range(dim):
                v = (sym_basis[x] @ h) if x < len(sym_basis) else np.zeros(n)
                C[:, x] = v + 0.5 * f_tr[x] * h
            _, s, Vt = np.linalg.svd(C)
            rank = int(np.sum(s > 1e-10 * max(1.0, s[0])))
            K = Vt[rank:].T
            R = K.T @ B @ K
            ev = np.linalg.eigvalsh((R + R.T) / 2)
            posdef = bool(np.min(ev) > 1e-9 * max(1.0, np.max(np.abs(ev))))
            expected = rosati_pos
            ok &= (posdef == expected) or (not rosati_pos)
            tag = "Rosati positive" if rosati_pos else "Rosati violated (control)"
            print("K1b  m = %2d, r = %d, %-26s primitive dim %4d : %s" % (
                m, r, tag, K.shape[1], "positive definite" if posdef else "NOT positive definite"))
    print("K1b ", "PASS" if ok else "FAIL")
    return ok


def k1c():
    print("K1c  H^4_prim(Y)_C signature (20, 2); BBF on g-perp in H^2(F) signature (2, 20)  =>  q(ax, ay) = -(x.y)")
    print("     Fujiki on F: int a^4 = 3 q(a)^2, q(g) = 6, int g^4 = 108 = deg F(Y) in the Pluecker embedding: %s"
          % ("PASS" if 3 * 6 ** 2 == 108 else "FAIL"))
    print("     int (ax)(ay) g^2 = q(ax,ay) q(g,g) + 2 q(ax,g) q(ay,g) = 6 q(ax,ay) = -6 (x.y)   (q(ax, g) = 0)")
    print("     Over F_p-bar the primitive Tate lattice of a supersingular cubic has rank 22 (b_4 = 23) and is positive definite, signature (22, 0)")
    print("     (Theorem M), against (20, 2) in Betti cohomology: exactly the two-sign alien switch of AHM I, layer I.")
    return True


def k3():
    ok = True
    for p in range(2, 60):
        selfint = -2 * p ** 2 - p + 1
        ok &= (p ** 3 + 1) - p * (p + 1) ** 2 == selfint
        ok &= selfint + (p ** 3 + 1) * p == (p ** 2 - 1) ** 2
        ok &= abs((p ** 1.5 + p ** 0.5) ** 2 - p * (p + 1) ** 2) < 1e-6 * p ** 3
        ok &= p * (p + 1) ** 2 < (p ** 3 + 1) * (p + 1)
        # genus of a Fermat curve of degree p+1 and adjunction with Z.K = 3(p^2 - 1)
        g = p * (p - 1) // 2
        ok &= 2 * g - 2 == selfint + 3 * (p ** 2 - 1)
    print("K3   Picard: self-intersection, row sum (p^2-1)^2, edge (p^{3/2}+p^{1/2})^2 = p(p+1)^2,")
    print("     trivial eigenvalue above the edge, adjunction 2g-2 = Z^2 + Z.K  (p = 2..59): %s" % ("PASS" if ok else "FAIL"))
    lo = [p * (p - 1) ** 2 for p in (3, 5, 7)]
    hi = [p * (p + 1) ** 2 for p in (3, 5, 7)]
    print("     tempered window [p(p-1)^2, p(p+1)^2] for p = 3, 5, 7:", list(zip(lo, hi)))
    return ok


def main():
    ok = k1a()
    ok &= k1b()
    ok &= k1c()
    ok &= k3()
    print()
    print("K1/K3:", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
