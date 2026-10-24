"""Exact verification of the ridge-damping counterexamples (Supplement, Section "Damping breaks the comparison").

Linear cascade, columns are signals. Teacher X_{l+1} = W_l X_l.
Uncompensated: Z_{l+1} = (W_l + E_l) Z_l.
Ridge-compensated: V_l = W_l + a_l W_l (X_l - Z_l) Z_l^T (Z_l Z_l^T + lam_l I)^{-1},
                   Z_{l+1} = (V_l + E_l) Z_l.
Rounding entries are independent fair signs scaled by s_l (s_l = 0 means E_l = 0), so
E[E A E^T | past] = s_l^2 tr(A) I for both schemes. All expectations are computed by exact
enumeration of every sign history with rational arithmetic. Standard library only.

Usage: python3 ridge_counterexamples.py
"""
from fractions import Fraction as F
from itertools import product


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def T(A):
    return [list(r) for r in zip(*A)]


def add(A, B, c=1):
    return [[a + c * b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def eye(n):
    return [[F(int(i == j)) for j in range(n)] for i in range(n)]


def inv(A):
    n = len(A)
    M = [list(r) + e for r, e in zip(A, eye(n))]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        piv = M[c][c]
        M[c] = [x / piv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [r[n:] for r in M]


def trace(A):
    return sum(A[i][i] for i in range(len(A)))


def run(X1, Ws, alphas, s, ridge):
    """ridge(Z, l) returns lambda_l > 0. Returns per-layer (C_u, C_c, G_u, G_c), exact."""
    Xs = [X1]
    for W in Ws:
        Xs.append(mm(W, Xs[-1]))
    paths = [(F(1), X1, X1)]
    stats = []
    for l, W in enumerate(Ws):
        signs = [None] if s[l] == 0 else list(product((-1, 1), repeat=len(W) * len(W[0])))
        new = []
        for p, Zu, Zc in paths:
            d = len(Zc)
            G = mm(Zc, T(Zc))
            lam = ridge(Zc, l)
            assert lam > 0
            V = add(W, mm(mm(mm(W, add(Xs[l], Zc, -1)), T(Zc)), inv([[G[i][j] + (lam if i == j else 0) for j in range(d)] for i in range(d)])), alphas[l])
            for sg in signs:
                if sg is None:
                    E = [[F(0)] * len(W[0]) for _ in W]
                else:
                    E = [[s[l] * sg[i * len(W[0]) + j] for j in range(len(W[0]))] for i in range(len(W))]
                q = p / len(signs)
                new.append((q, mm(add(W, E), Zu), mm(add(V, E), Zc)))
        paths = new
        X = Xs[l + 1]
        C = lambda k: sum((q * trace(mm(add(X, z[k], -1), T(add(X, z[k], -1)))) for q, *z in paths), F(0))
        G = lambda k: sum((q * trace(mm(z[k], T(z[k]))) for q, *z in paths), F(0))
        stats.append((C(0), C(1), G(0), G(1)))
    return stats


def fr(*rows):
    return [[F(x) for x in r] for r in rows]


def construction_constant(s_mid):
    X1 = fr([1])
    Ws = [fr([4], [0]), fr([F(1, 4), 1], [0, 1]), fr([-4, 5]), fr([1])]
    lam = F(85, 16)
    return run(X1, Ws, [0, 0, 1, 0], [F(1), s_mid, s_mid, F(4)], lambda Z, l: lam)


def construction_trace(s_mid):
    X1 = fr([F(1, 6), 0], [0, 1])
    Ws = [fr([72, -6], [0, 1]), fr([F(1, 6), 1], [0, 1]), fr([4, -5]), fr([1])]
    return run(X1, Ws, [0, 0, 1, 0], [F(1), s_mid, s_mid, F(3)],
               lambda Z, l: trace(mm(Z, T(Z))) / len(Z))


if __name__ == "__main__":
    out = {}
    for name, fn in [("constant ridge 85/16", construction_constant), ("trace ridge tr(G)/d", construction_trace)]:
        for s_mid in (F(0), F(1, 1000)):
            st = fn(s_mid)
            Cu, Cc, Gu, Gc = st[-1]
            dC, dG = Cc - Cu, Gc - Gu
            print(f"{name:22s} s_mid={str(s_mid):7s} final C_c-C_u = {str(dC) if dC.denominator < 10**6 else float(dC)} ({float(dC):.6f}), "
                  f"G_c-G_u = {float(dG):.6f}")
            assert dC > 0 and dG > 0
            out[(name, s_mid)] = (dC, dG)
    assert out[("constant ridge 85/16", F(0))] == (F(149, 450), F(629, 450))
    print("ALL EXACT CHECKS PASSED")
