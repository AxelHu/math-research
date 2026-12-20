#!/usr/bin/env python3
"""Exact checks of finite transfer identities. No discretization of Haar integrals."""

from collections import Counter
from fractions import Fraction
from itertools import product

DIGITS = tuple(product(range(-6, 7), repeat=2))
ROTATION = (-117, -44)
Q = Fraction(125, 169)


def multiply(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c


def phases(v, n):
    """At step i, the denominator is 5 * 125**i."""
    out = [v]
    for _ in range(n):
        out.append(multiply(out[-1], ROTATION))
    for i, (a, b) in enumerate(out):
        assert a * a + b * b == (5 * 125**i)**2
    return out


def mark(u, H):
    """Overlapping half-open intervals with endpoints in units of 1/H."""
    c, d = u
    return ((-4*H + c, -H + d, 3),
            (-2*H + d, 3*H + c, -2),
            (-H + c, 3*H + d, 1 if c >= 0 else -1))


def jumps(pieces):
    counts = Counter()
    for left, right, weight in pieces:
        assert left < right
        counts[left] += weight
        counts[right] -= weight
    return counts


def direct(v, n, pieces):
    """Compute S_w(0) as a Gaussian numerator with denominator 125**(2*n)."""
    multipliers = []
    p = (1, 0)
    for i in range(n):
        scale = 125**(2*(n-i))
        multipliers.append((scale*p[0], scale*p[1]))
        p = multiply(p, ROTATION)
    counts = Counter()
    for word in product(DIGITS, repeat=n):
        x = y = 0
        for digit, factor in zip(word, multipliers):
            a, b = multiply(digit, factor)
            x += a
            y += b
        centre = v[0]*x - v[1]*y
        for left, right, weight in pieces:
            counts[centre + left] += weight
            counts[centre + right] -= weight
    return counts


def backwards(orbit, pieces):
    """Apply one inverse level at a time, combining equal breakpoints early."""
    counts = jumps(pieces)
    n = len(orbit) - 1
    for i in reversed(range(n)):
        c, d = orbit[i]
        shifts = Counter((c*a - d*b)*125**(2*(n-i)) for a, b in DIGITS)
        new = Counter()
        for t, weight in counts.items():
            for shift, times in shifts.items():
                new[shift + t] += weight*times
        counts = new
    return counts


def sweep(counts):
    previous = min(counts)
    height = signed = absolute = peak = 0
    for point, delta in sorted(counts.items()):
        length = point - previous
        signed += height*length
        absolute += abs(height)*length
        height += delta
        peak = max(peak, abs(height))
        previous = point
    assert height == 0
    return signed, absolute, peak


def main():
    print("Rational phases v=(a+i*b)/5. Units on the output line are 1/(5*125**(2*n)).")
    print("a b n  jump_sites  signed_mass  absolute_mass  input_absolute_mass  peak_before_scaling")
    for v in ((5, 0), (3, 4), (-4, 3), (4, -3)):
        for n in range(3):
            orbit = phases(v, n)
            H = 5 * 125**n
            D = H * 125**n
            pieces = mark(orbit[-1], H)
            data = direct(v, n, pieces)
            assert data == backwards(orbit, pieces)
            signed, absolute, high = sweep(data)
            s_in, a_in, _ = sweep(jumps(pieces))
            s = Q**n * Fraction(signed, D)
            a = Q**n * Fraction(absolute, D)
            assert s == Fraction(s_in, H)
            assert a <= Fraction(a_in, H)
            print(*v, n, len(data), s, a, Fraction(a_in, H), high)
    print("PASS direct words, one-level recurrence, signed mass and L1 contraction")


if __name__ == "__main__":
    main()
