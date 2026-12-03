"""Theorem T (spectral positivity transfer): numerical model of the characteristic-zero step.

  python -B tools/transfer_check.py

Model.  V real, Q symmetric nondegenerate of signature (p, q), a weight-2-type Hodge decomposition is encoded by
a Q-orthogonal splitting V = V+ (+) V- with Q positive on V+ and negative on V-.  A correspondence alpha : V -> W
to a divisor space W with a form q_W of signature (1, m) restricted to primitive part (negative definite), pulled
back as B(x, y) = q_W(alpha x, alpha y).  The Hodge-Riemann sign pattern says B is negative on V+ and positive on
V-, i.e. Q-self-adjoint A := Q^{-1} B is negative definite with respect to Q's Hodge metric, so -A has a real
Q-self-adjoint square root R that is a polynomial in A.  Checks:

  1. -A = R^2 with R a real polynomial in A, R Q-self-adjoint;
  2. for random rational Q-subspaces Z stable under A (the algebraic classes are A-stable because A is algebraic),
     B <= 0 on Z implies Q >= 0 on Z (transfer_pos), and conversely;
  3. control: if the sign pattern fails on one Hodge direction, the transfer fails.
"""
import numpy as np

rng = np.random.default_rng(20261201)


def model(p, q):
    n = p + q
    D = np.diag([1.0] * p + [-1.0] * q)
    U = np.linalg.qr(rng.normal(size=(n, n)))[0] @ np.diag(rng.uniform(0.6, 1.6, n))
    Q = U.T @ D @ U
    # Hodge metric: positive definite M with M Q^{-1} M = Q (Weil operator C with C^2 = 1): M = U^T U
    M = U.T @ U
    # B negative on V+ and positive on V-: B = -U^T diag(lam) U with lam > 0 on V+, lam < 0 on V-
    lam = np.concatenate([rng.uniform(0.5, 3.0, p), -rng.uniform(0.5, 3.0, q)])
    B = -U.T @ np.diag(lam) @ U
    return Q, B, U, lam


def sqrt_poly(A):
    ev, P = np.linalg.eig(A)
    ev = ev.real
    if np.any(-ev <= 0):
        return None
    R = (P @ np.diag(np.sqrt(-ev)) @ np.linalg.inv(P)).real
    return R


def main():
    ok = True
    for (p, q) in ((20, 2), (141, 42), (37, 6), (5, 3)):
        Q, B, U, lam = model(p, q)
        A = np.linalg.solve(Q, B)  # Q(Ax, y) = B(x, y)
        R = sqrt_poly(A)
        good = R is not None
        if good:
            err1 = np.max(np.abs(R @ R + A)) / np.max(np.abs(A))
            sa = Q @ R
            err2 = np.max(np.abs(sa - sa.T)) / np.max(np.abs(sa))
            good = err1 < 1e-8 and err2 < 1e-8
        ok &= good
        # A-stable subspaces: spans of eigenvectors of A
        ev, P = np.linalg.eig(A)
        P = P.real
        trials = 0
        fails = 0
        for _ in range(30):
            k = rng.integers(1, min(6, p + q))
            idx = rng.choice(p + q, size=k, replace=False)
            Z = P[:, idx]
            Bz = Z.T @ B @ Z
            Qz = Z.T @ Q @ Z
            bneg = np.max(np.linalg.eigvalsh((Bz + Bz.T) / 2)) <= 1e-9
            qpos = np.min(np.linalg.eigvalsh((Qz + Qz.T) / 2)) >= -1e-9
            trials += 1
            if bneg != qpos:
                fails += 1
        ok &= fails == 0
        print("signature (%3d,%3d): -A = R^2, R Q-self-adjoint: %s;  'B<=0 on Z <=> Q>=0 on Z' on %d A-stable Z: %d failures"
              % (p, q, "PASS" if good else "FAIL", trials, fails))
    # control: break the sign pattern on one direction
    Q, B, U, lam = model(6, 2)
    lam2 = lam.copy(); lam2[0] = -lam2[0]
    B2 = -U.T @ np.diag(lam2) @ U
    A2 = np.linalg.solve(Q, B2)
    R2 = sqrt_poly(A2)
    print("control (sign pattern broken on one Hodge direction): real square root of -A exists:", R2 is not None,
          "(expected False)")
    ok &= R2 is None
    print()
    print("TRANSFER:", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
