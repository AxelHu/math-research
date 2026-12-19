"""Exact checks for the pencil and trisecant bounds in preprint #184.

Use Python 3.10 or newer. The first check pulls the tautological bundle to
an ordered product and integrates by intersecting point and diagonal classes.
It is independent of the Picard bundle expression in the paper.
"""

from collections import defaultdict
from math import comb, factorial


def intersect(state, i: int, j: int, genus: int):
    """Multiply by x_i if j=i, and by the (i,j) diagonal otherwise.

    A state lists the equal-coordinate blocks and whether the common
    coordinate in each block already carries a point class. A second point
    class in a block vanishes. An edge within one block contributes the
    first Chern class of the tangent bundle of the curve.
    """
    left = next(block for block in state if i in block[0])
    right = next(block for block in state if j in block[0])
    others = tuple(block for block in state if block != left and block != right)
    if left == right:
        if left[1]:
            return (), 0
        factor = 1 if i == j else 2 - 2 * genus
        merged = left[0], True
    else:
        if left[1] and right[1]:
            return (), 0
        factor = 1
        merged = tuple(sorted(left[0] + right[0])), left[1] or right[1]
    return tuple(sorted((*others, merged))), factor


def ordered_integral(genus: int, a: int) -> int:
    """Integrate degree b of product_i (1-w_i)^(-1) on C^b.

    The ordered filtration of the tautological bundle has roots
    w_i = deg(W) x_i - sum_{j<i} diag(i,j).
    """
    b = a + 1
    degree = genus + 2 * a - 1
    start = tuple(((i,), False) for i in range(b))
    # The degree of a class is b minus the number of still free blocks.
    total = {start: 1}
    for i in range(b):
        summed = defaultdict(int, total)
        layer = total
        for _ in range(b):
            following = defaultdict(int)
            for state, coefficient in layer.items():
                for j in range(i + 1):
                    result, factor = intersect(state, i, j, genus)
                    if factor:
                        amount = coefficient * factor * (degree if i == j else -1)
                        following[result] += amount
                        summed[result] += amount
            layer = following
            if not layer:
                break
        total = summed
    integral = sum(value for state, value in total.items() if all(mark for _, mark in state))
    assert integral % factorial(b) == 0
    return integral // factorial(b)


def check_intersections() -> None:
    checked = 0
    for a in range(1, 6):
        # Both expressions are polynomials in G of degree at most a+1.
        for genus in range(7 * a + 5, 7 * a + 5 + a + 2):
            count = ordered_integral(genus, a)
            assert count == comb(genus, a + 1) - comb(genus, a)
            checked += 1
    assert ordered_integral(45, 2) == 13200
    print("Ordered products checked:", checked + 1)


def check_bounds() -> None:
    improved = 0
    for d in range(1, 10001):
        e = 2 * d + 7
        genus = (e - 1) * (e - 2) // 2
        a = (e - 3) // 6
        n = genus - a
        q = genus - 2 * a - 1
        m = e * (2 * d + e)
        discr = 2 * genus - 2 + 2 * n
        assert m == 4 * genus - 4 - e
        assert e - 4 >= 2 * a + 2
        assert genus >= 7 * a + 5
        assert q >= 18 * a * a + 7 * a > (6 * a + 2) * (a + 1)
        gap = m * q - discr * (2 * q - n)
        assert gap == (6 * a + 2 - e) * q + (6 * a + 2) * (a + 1)
        assert gap < 0
        lower = genus - (e - 1) // 2
        old_upper = genus - (e + 3) // 4 - 1
        assert lower <= min(q - 1, old_upper)
        if q - 1 < old_upper:
            improved += 1
    print("Plane cases: 10000; strict improvements from the general bound:", improved)


def check_eleven() -> None:
    genus, degree, pencil = 45, 165, 43
    q, fixed = 41, 40
    assert 2 * genus - 2 - fixed == 48
    assert 2 * genus - 2 + 2 * pencil == 174
    assert 174 * (2 * q - pencil) - degree * q == 21
    for n in range(1, 45):
        assert min(2 * n - 46, 88 - 2 * n) <= 21
    assert (2 - 7) + 40 == 35
    triples = comb(45, 3) - comb(45, 2)
    # The classical plane-section form of the trisecant number.
    assert triples == comb(48 - 2, 3) - (48 - 4) * genus == 13200
    pairs = 3 * triples
    min_points = 282
    assert comb(min_points - 1, 2) == 39340 < pairs == 39600 <= comb(min_points, 2)
    assert min_points > degree - 2 * fixed == 85
    assert genus - (11 - 1) // 2 == q - 1 == 40
    print("Trisecants:", triples)
    print("Distinct pairs:", pairs)
    print("At least", min_points, "zeros on a test curve of degree", degree - 2 * fixed)
    print("Last transverse degree:", q - 1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_intersections()
    check_bounds()
    check_eleven()
