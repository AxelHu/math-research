"""Exact endpoint certificates. Run with python3 endpoints.py."""

from fractions import Fraction


def log_mantissa(x):
    """Enclose log x for 1 <= x <= 2 by the atanh series."""
    assert 1 <= x <= 2
    y = (x - 1) / (x + 1)
    n = 21
    lo = 2 * sum(y ** (2*j + 1) / (2*j + 1) for j in range(n))
    tail = 2 * y ** (2*n + 1) / ((2*n + 1) * (1 - y*y))
    return lo, lo + tail


LOG2_LO, LOG2_HI = log_mantissa(Fraction(2))


def entropy(weights):
    assert all(x >= 0 for x in weights) and sum(weights) > 0
    lo = hi = Fraction(0)
    for weight in weights:
        if not weight:
            continue
        p = Fraction(weight, sum(weights))
        k = 0
        while p * 2**k < 1:
            k += 1
        a, b = log_mantissa(p * 2**k)
        lo += p * (k * LOG2_LO - b)
        hi += p * (k * LOG2_HI - a)
    return lo, hi


def product(p, q, period):
    out = [0] * (period or (len(p) + len(q) - 1))
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[(i + j) % len(out)] += a*b
    return out


def display(bounds):
    lo, hi = bounds
    scale = 10**14

    def digits(n):
        return "%d.%014d" % divmod(n, scale)

    return "[" + digits(lo*scale // 1) + ", " + digits(-(-hi*scale // 1)) + "]"


def check(center, target, limit, period, endpoints):
    unit = 10**6
    chord = [Fraction(0), Fraction(0)]
    for sign, (p, q) in zip((-1, 1), endpoints, strict=True):
        assert sum(p) == sum(q) == unit
        assert len(p) <= (period or 7) and len(q) <= (period or 7)
        x, y, z = entropy(p), entropy(q), entropy(product(p, q, period))
        assert x[0] >= Fraction(center + sign*40000, unit)
        assert y[0] >= Fraction(center, unit)
        print("left" if sign < 0 else "right", display(x), display(y), display(z))
        for k in (0, 1):
            chord[k] += z[k] / 2
    assert chord[1] < Fraction(limit)
    assert Fraction(target, unit) - chord[1] > Fraction(8, 100000)
    print("chord", display(chord), "<", limit)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    # The unwrapped output is an upper bound even when the product wraps.
    check(613613, 919100, "0.919018453", 0, [
        ([781215, 206555, 12014, 215, 1],
         [758841, 224945, 15846, 365, 3]),
        ([3, 1464, 98352, 800362, 98352, 1464, 3],
         [2, 1034, 90348, 817232, 90348, 1034, 2]),
    ])
    check(570979, 863600, "0.863493", 5, [
        ([809217, 180179, 10013, 339, 252],
         [788536, 197501, 13145, 510, 308]),
        ([2482, 85763, 823510, 85763, 2482],
         [1920, 78564, 839032, 78564, 1920]),
    ])
