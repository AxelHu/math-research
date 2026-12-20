#!/usr/bin/env python3
"""Exact two-run collisions for the quartic example in Section 6.

Decimal arithmetic proposes a short polynomial. All tests on the
digits, runs, gaps, and total maps use integer arithmetic in Z[X]/(P).
"""

from decimal import Decimal, localcontext


P = (1, -1, -1, -1, 1)
ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)


def multiply_x(v):
    a, b, c, d = v
    return (-d, a + d, b + d, c + d)


def divide_x(v):
    a, b, c, d = v
    return (a + b, a + c, a + d, -a)


def add(v, w):
    return tuple(x + y for x, y in zip(v, w))


def scale(c, v):
    return tuple(c * x for x in v)


def times_t(v):
    return add(multiply_x(v), divide_x(v))


def evaluate(digits):
    """Low powers first. Equality is equality of all four coordinates."""
    value = ZERO
    for digit in reversed(digits):
        value = add(multiply_x(value), (digit, 0, 0, 0))
    return value


def propose(level):
    """Construct z=(X+X^{-1}-2)^level X^{-j} and a small-digit lift.

    In the basis 1,X,X²,X³, the projector to the unit circle directions
    is (t_plus*I - (X + X^{-1})) / (t_plus - t_minus).
    On these directions iterating X^{-1} satisfies a stable second-order
    scalar recurrence. The rounded fourth coordinates of the iterates
    are the coefficients of a multiple of P added to z. This follows
    from X v(X)=(Xv)(X)+v[3]P(X), with Xv reduced to degree three.
    """
    with localcontext() as ctx:
        ctx.prec = 72
        root = Decimal(13).sqrt()
        tp, tm = (1 + root) / 2, (1 - root) / 2
        alpha = (tp + (tp * tp - 4).sqrt()) / 2
        size = (2 - tm) ** level
        j = int(size.ln() / alpha.ln()) - 5
        n = int(12 * size) + 1
        if j <= 0:
            raise ValueError("choose level at least 3")

        z = ONE
        for _ in range(level):
            z = add(times_t(z), scale(-2, z))
        for _ in range(j):
            z = divide_x(z)
        projected = scale(1 / root, add(scale(tp, z), scale(-1, times_t(z))))
        last, current = projected[3], divide_x(projected)[3]
        digits = list(z) + [0] * (n - 1)
        for i in range(1, n):
            q = round(current * (n - i) / n)
            for k, p in enumerate(P):
                digits[i - 1 + k] += q * p
            last, current = current, tm * current - last

    assert evaluate(digits) == z != ZERO
    return digits, 2 * j - 1


def collision(level):
    """Inverting X changes z into X^{2j}z, giving the second run."""
    digits, gap = propose(level)
    assert all(type(x) is int and abs(x) <= 2 for x in digits)
    n = len(digits)
    first = list(reversed(digits))
    second = [-d for d in digits]
    assert evaluate(first + [0] * gap + second) == ZERO

    # Compare two honest spellings with a common nonconstant guard.
    guard = [i % 3 for i in range(gap)]
    words = []
    for sign in (1, -1):
        left = [max(0, sign * d) for d in first]
        right = [max(0, sign * d) for d in second]
        words.append(left + guard + right)
    a, b = words
    assert all(0 <= x <= 2 for x in a + b)
    assert len(a) == len(b) == 2 * n + gap
    difference = [x - y for x, y in zip(a, b)]
    # P is reciprocal and X is a unit. Reversing the first run preserves
    # non-vanishing and keeps the intermediate integers much smaller.
    assert evaluate(difference[:n][::-1]) != ZERO
    assert evaluate(difference[-n:]) != ZERO
    assert a[n:n+gap] == b[n:n+gap]
    assert evaluate(difference) == ZERO
    print(f"level={level}  run={n}  gap={gap}  max_digit={max(map(abs, digits))}"
          f"  second_residue={evaluate(second)}")
    return gap


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O to enable exact checks")
    gaps = [collision(i) for i in range(3, 9)]
    assert all(u < v for u, v in zip(gaps, gaps[1:]))
    print("All exact collisions verified in the quartic order.")
