"""Theorem thm:relu and the paired output excess for Example ex:noflip."""

from fractions import Fraction

import numpy as np


X = np.array([[1., -1., 1.], [-1., 1., 1.]])
W1 = np.eye(2)
W2 = np.array([[1., -2.], [-1., -1.]])
X2 = np.maximum(W1 @ X, 0.)
X3 = np.maximum(W2 @ X2, 0.)


def row_projector(z):
    zt = z.swapaxes(-1, -2)
    return zt @ np.linalg.solve(z @ zt, z)


def theorem_bound(t, order=12):
    """Tensor Gauss–Legendre expectation over the four uniform E1 entries."""
    nodes, weights = np.polynomial.legendre.leggauss(order)
    grid = np.meshgrid(*([nodes] * 4), indexing="ij")
    e1 = t * np.stack(grid, axis=-1).reshape(-1, 2, 2)
    probability = np.prod(np.meshgrid(*([weights / 2] * 4), indexing="ij"),
                          axis=0).ravel()
    z = np.maximum((W1 + e1) @ X, 0.)
    p = row_projector(z)
    delta = X2 - z
    moment = delta @ delta.swapaxes(-1, -2)

    # K2 = V2 = 0 (first-stage k = 0). In eq:defK only the alpha2 = 1
    # source remains. The three distinct hidden masks give singleton cells.
    total = 0.
    for c, selector in enumerate(np.eye(X.shape[1])):
        j = np.diag(selector)
        f = np.diag((W2 @ X2)[:, c] > 0) @ W2
        k = np.linalg.norm(p @ j - j @ p, ord=2, axis=(-2, -1))
        weighted_moment = np.einsum("n,n,nij->ij", probability, k, moment)
        total += np.trace(f @ weighted_moment @ f.T)
    return float(total)


def paired_excess(t):
    """Replay the shared E1, E2 draws and squared ReLU losses in part (a)."""
    seed = 4242 + int(round(t * 1e7))
    # For these one-word integer seeds, passing a list selects the MT19937
    # array initialization used by Python's random.Random(seed).
    rng = np.random.RandomState([seed])
    runs = 400_000
    batch = 10_000
    total = 0.
    for start in range(0, runs, batch):
        size = min(batch, runs - start)
        errors = (2 * rng.random_sample((size, 2, 2, 2)) - 1) * t
        e1, e2 = errors[:, 0], errors[:, 1]
        z = np.maximum((W1 + e1) @ X, 0.)
        base = (W2 + e2) @ z
        compensated = base + W2 @ (X2 - z) @ row_projector(z)
        loss_base = np.sum((np.maximum(base, 0.) - X3) ** 2, axis=(-2, -1))
        loss_comp = np.sum((np.maximum(compensated, 0.) - X3) ** 2, axis=(-2, -1))
        total += np.sum(loss_comp - loss_base)
    return float(total / runs)


def main():
    rows = []
    print(f"{'t':>13} {'bound':>15} {'excess':>15} {'bound/excess':>13}")
    for denominator in (2000, 1000, 600, 200, 100, 50, 20, 10):
        t = float(Fraction(1, denominator))
        bound = theorem_bound(t)
        excess = paired_excess(t)
        ratio = bound / excess
        print(f"{t:13.9g} {bound:15.8e} {excess:15.8e} {ratio:13.6f}")
        rows.append(f'  {{"t": {t}, "bound": {bound}, "excess": {excess}, "ratio": {ratio}}}')
    with open(__file__.rsplit(".", 1)[0] + ".json", "w", encoding="utf-8") as out:
        out.write("[\n" + ",\n".join(rows) + "\n]\n")


if __name__ == "__main__":
    main()
