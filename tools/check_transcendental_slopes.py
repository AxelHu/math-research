"""Replay the finite rational checks for Section 7.3, including p = 65."""

from fractions import Fraction
from itertools import product


def image_of_zero(k, word):
    """Compose from right to left, using the original denominator q."""
    a = 2 * k
    p = a * a + 1
    x = y = Fraction(0)
    for symbol in reversed(word):
        if symbol is None:
            x, y = x / 2, -y / 2
        else:
            c, real_bit, imag_bit = symbol
            u = a * x - y + 2 * c + real_bit
            v = x + a * y + imag_bit
            x, y = (a * u - v) / (2 * p), (u + a * v) / (2 * p)
    return x, y


def prefix_height(word):
    drift, sign, height = 0, 1, 1
    for symbol in word:
        if symbol is None:
            sign = -sign
        else:
            drift += sign
        height = max(height, 1 + abs(drift))
    return height


def check(k, n):
    p = 4 * k**2 + 1
    alphabet = [*product(range(p), range(2), range(2)), None]
    classes = {}
    pure = set()
    for word in product(alphabet, repeat=n):
        point = image_of_zero(k, word)
        denominator = 2**n * p**prefix_height(word)
        assert all(denominator % z.denominator == 0 for z in point)
        if None not in word:
            assert point not in pure
            pure.add(point)
        labels = tuple(None if j is None else j[0] for j in word)
        cell = classes.setdefault(labels, set())
        assert point not in cell
        cell.add(point)

    assert len(pure) == (4 * p)**n
    assert len(classes) == (p + 1)**n
    for labels, points in classes.items():
        assert len(points) == 4**(n - labels.count(None))
    print(k, p, n, len(pure), len(classes), sum(map(len, classes.values())))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("k p n pure label_classes all")
    check(1, 3)
    check(4, 2)
