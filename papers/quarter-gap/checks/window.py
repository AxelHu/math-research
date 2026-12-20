#!/usr/bin/env python3
"""Finite illustration of the class-dependent insertion in Section 3."""

from math import fsum, log2


def low_atoms(k, draws):
    """Weights have a common denominator. Atoms are in units of the mesh."""
    atoms = [(0, 1)]
    for j in range(k // 2):
        digit = 3 * 2 ** (k - 2 - 2 * j)
        left = 1 if j < draws else 63
        atoms = [(x + offset, count * weight)
                 for x, count in atoms for offset, weight in ((0, left), (digit, 1))]
    return atoms


def entropy(k, spike, diffuse, scale_numerator, scale_denominator):
    """Push the entire law to the image grid, using integer cell labels.

    X has a spike of mass 1/2 at zero, and its upper half is diffuse.
    The diffuse component is uniform on the upper 2^(k-1) grid points.
    """
    width = 2 ** (k - 1)
    n = 6 * width + 2
    mass = [0] * n
    delta = [0] * n
    spike_weight = sum(count for _, count in spike)
    diffuse_weight = sum(count for _, count in diffuse)
    for x, count in spike:
        position = (scale_numerator * x) // scale_denominator
        mass[position] += count * width * diffuse_weight
    for x, count in diffuse:
        start = width + (scale_numerator * x) // scale_denominator
        delta[start] += count * spike_weight
        delta[start + width] -= count * spike_weight
    current = 0
    for j, change in enumerate(delta):
        current += change
        mass[j] += current
    total = 2 * width * spike_weight * diffuse_weight
    assert sum(mass) == total and min(mass) >= 0
    return log2(total) - fsum(n * log2(n) for n in mass if n) / total


def trial(k, samples, adaptive):
    """Midpoint quadrature for M in [1,2], with no floating grid tests."""
    # Auxiliary digits are fair. Reference digits have probabilities 63:1.
    cost_per_time = (-1 + 0.5 * log2(64 * 64 / 63)) / 2
    c = 0.4 / cost_per_time
    r = 0.5
    target = k * (r - c * cost_per_time) + (1 - r + c * cost_per_time) * (k + 1) / 2
    # The spike has information 1, the diffuse points have information k.
    spike_time = k - 1 if adaptive else k
    diffuse_time = 0 if adaptive else k
    spike = low_atoms(k, spike_time // 2)
    diffuse = low_atoms(k, diffuse_time // 2)
    H = fsum(entropy(k, spike, diffuse, 2 * samples + 2 * j + 1, 2 * samples)
             for j in range(samples)) / samples
    # Charge the full allocated time even for an incomplete last pair.
    return H - c * cost_per_time * (spike_time + diffuse_time) / 2, target


def check():
    print("k   samples     adaptive       fixed       target")
    for k in (6, 8, 10, 12, 14):
        for n in (31, 47):
            adaptive, target = trial(k, n, True)
            fixed, _ = trial(k, n, False)
            assert adaptive > fixed
            print(f"{k:2}  {n:5}       {adaptive:8.5f}    {fixed:8.5f}    {target:8.5f}")
    print("One-window illustration only. The proof allows a sublinear error.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    check()
