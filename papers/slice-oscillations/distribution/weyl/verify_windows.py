"""Finite periodic models for fixed and changing delays.

Each angular value is the exact length of a union of rational outer
intervals at depth two. The 48 chosen directions are periodized solely
for the finite test. The actual rotation has infinite order.
"""

from fractions import Fraction
from itertools import product

PERIOD = 48
DIGITS = tuple(product(range(-6, 7), repeat=2))
SCALES = (Fraction(0), Fraction(1, 3), Fraction(1))


def interval_length(starts, radius):
    """All interval centres and the common radius are integers."""
    size = 0
    last = None
    for centre in sorted(starts):
        if last is None:
            size = 2 * radius
        else:
            size += min(2 * radius, centre - last)
        last = centre
    return size


def projected_values():
    # v_j=(a+ib)/den. The next phase is v_j * conjugate(b_0)/125,
    # with b_0=-117+44i. No rescaling of the phase numerators is needed.
    a, b, den = 3, 4, 5
    lengths = []
    for _ in range(PERIOD):
        assert a * a + b * b == den * den
        c, d = -117 * a + 44 * b, -44 * a - 117 * b
        first = [15625 * (a*x - b*y) for x, y in DIGITS]
        next_digit = [c*x - d*y for x, y in DIGITS]
        centres = [u + v for u in first for v in next_digit]
        assert len(centres) == 169 ** 2
        # K is inside the radius-nine ball. The tail after two digits
        # has radius 9/15625, or 9 * den in these units.
        radius = 9 * den
        size = interval_length(centres, radius)
        # Recheck independently, retaining overlaps in an event sweep.
        events = []
        for z in centres:
            events.extend(((z - radius, 1), (z + radius, -1)))
        active = 0
        previous = 0
        length = 0
        for point, change in sorted(events):
            if active:
                length += point - previous
            active += change
            previous = point
        assert active == 0 and size == length
        lengths.append(Fraction(size, 15625 * den))
        a, b, den = c, d, 125 * den
    return lengths


def average(values):
    return sum(values, Fraction()) / PERIOD


def periodic_model(lengths):
    energy = average(x*x for x in lengths)
    mean = average(lengths)
    var = energy - mean*mean
    assert var > 0 and min(lengths) > 0 and max(lengths) <= 25
    largest = 0
    for lag in range(PERIOD):
        pairs = list(zip(lengths, lengths[lag:] + lengths[:lag]))
        covariance = average((x - mean) * (y - mean) for x, y in pairs)
        gap = average((x-y)**2 for x, y in pairs)
        assert gap == 2*(var-covariance)
        assert gap > 0 or lag == 0
        fixed = []
        free = []
        for a in SCALES:
            for b in SCALES:
                value = average((a*x - b*y)**2 for x, y in pairs)
                free.append(value)
                if a == b:
                    assert value == a*a * gap
                    fixed.append(value)
        assert min(fixed) == 0 and max(fixed) == gap
        assert max(free) == max(energy, gap)
        if lag == 0:
            assert max(fixed) == 0 and max(free) == energy
        majorant = average(max(x, y)**2 for x, y in pairs)
        assert max(free) <= majorant
        for delta in (Fraction(1, 8), Fraction(1), Fraction(8)):
            assert majorant <= energy + delta + 625 * gap / delta
        largest = max(largest, gap)
    print("first three lengths", *(str(x) for x in lengths[:3]))
    print("moment", f"{float(energy):.9f}", "maximum squared gap", f"{float(largest):.9f}")
    print("lag zero, common scale", 0, "independent scales", f"{float(energy):.9f}")


def sliding():
    # Exhaust the start-position lemma on a signed alphabet.
    cases = 0
    for word in product((-2, 0, 3), repeat=8):
        for n in range(1, 8):
            sums = [sum(word[i:i+n]) for i in range(len(word) - n + 1)]
            assert all(abs(b - a) <= 5 for a, b in zip(sums, sums[1:]))
            for j in range(min(sums), max(sums) + 1):
                assert min(abs(x - j) for x in sums) <= 2
            cases += 1
    print("sliding windows checked", cases)


if __name__ == "__main__":
    lengths = projected_values()
    print("integer interval sweeps", PERIOD, "addresses per phase", 169**2)
    periodic_model(lengths)
    sliding()
    print("PASS periodic identities, majorants and exhaustive sliding tests")
