"""Finite disk sweeps for the addendum to preprint 218.

The first generation uses all endpoint events on the circle. At the
second generation the normals are fixed. Every endpoint is closed.
No approximation to the limiting slice dimension is asserted.
"""

from collections import Counter
from functools import cmp_to_key
from itertools import product


DIGITS = tuple(product(range(-6, 7), repeat=2))


def require(condition, data):
    if not condition:
        raise ArithmeticError(data)


def sign(a, b, d):
    """Sign of a+b*sqrt(d) for d>0, including exact cancellations."""
    if not b:
        return (a > 0) - (a < 0)
    if b < 0:
        return -sign(-a, -b, d)
    if a >= 0:
        return 1
    return (b * b * d > a * a) - (b * b * d < a * a)


def max_prefixes(events, d):
    """Each event consists of two surd coefficients, +1/-1 and a prefix."""
    def compare(left, right):
        order = sign(left[0] - right[0], left[1] - right[1], d)
        if order:
            return order
        # At a tie, all opening endpoints precede all closing endpoints.
        return right[2] - left[2]

    if all(event[1] == 0 for event in events):
        events.sort(key=lambda event: (event[0], -event[2]))
    else:
        events.sort(key=cmp_to_key(compare))
    active = Counter()
    peak = 0
    for _, _, change, prefix in events:
        active[prefix] += change
        require(active[prefix] >= 0, prefix)
        if active[prefix] == 0:
            del active[prefix]
        peak = max(peak, len(active))
    require(not active, "unclosed disks")
    return peak


def first_generation():
    """Use one of each opposite pair of grid differences (x,y)."""
    count = peak = 0
    for x, y in product(range(-12, 13), repeat=2):
        if (x, y) <= (0, 0):
            continue
        norm = x * x + y * y
        for gap, branch in product((-18, 0, 18), (-1, 1)):
            # 125 Re(v (x+iy)) = gap. The normal has denominator 125*norm.
            d = 125**2 * norm - gap**2
            a, b = gap * x, branch * y
            c, e = -gap * y, branch * x
            require(d > 0, d)
            require(a * b + c * e == 0, "mixed term")
            require(a*a + c*c + d*(b*b + e*e) == (125 * norm)**2, "unit")
            require(a*x - c*y == gap*norm and b*x == e*y, "event equation")
            events = []
            for i, j in DIGITS:
                constant = a*i - c*j
                radical = b*i - e*j
                for step in (1, -1):
                    events.append((constant - step*9*norm, radical, step, (i, j)))
            peak = max(peak, max_prefixes(events, d))
            count += 1
    # Every open arc's maximum is attained at an endpoint by closedness.
    require(peak == 13, peak)
    print(f"Level one: {count} event normals with multiplicity, global U(1,0) = {peak}")


def second_generation():
    # Multiplying by b gives integer centres b*d0+d1 and radius 9/125.
    # Write T(v)=(r+i*s)/den with den a positive integer.
    for name, r, s, den in (("b/125", 1, 0, 1), ("1", -117, -44, 125)):
        require(r*r + s*s == den*den, "normal")
        first = []
        both = []
        for i, j in DIGITS:
            for x, y in DIGITS:
                real = -117*i - 44*j + x
                imag = 44*i - 117*j + y
                centre = 125 * (r*real - s*imag)
                for step in (1, -1):
                    endpoint = centre - step * 9 * den
                    first.append((endpoint, 0, step, (i, j)))
                    both.append((endpoint, 0, step, (i, j, x, y)))
        prefixes = max_prefixes(first, 1)
        words = max_prefixes(both, 1)
        require(1 <= prefixes <= 13 and prefixes <= words <= 13 * prefixes, name)
        if name == "b/125":
            # At this normal, second-level centres project to integers.
            counts = Counter(-117*i - 44*j + x for i, j in DIGITS for x in range(-6, 7))
            require(prefixes == max(counts.values()), "prefix multiplicities")
            require(words == 13 * prefixes, "word multiplicities")
        else:
            # The line through the origin hits all first digits (0,j).
            require(prefixes == 13, "vertical line")
            # Different first real coordinates are separated. Within one
            # coordinate the projected second digits fit in a window of 18.
            values = [-117*x + 44*y for x, y in DIGITS]
            require(max(values) - min(values) + 18 < 125**2, "row separation")
            window = max(sum(z <= v <= z + 18 for v in values) for z in values)
            require(window == 4 and words == 13 * window, "vertical word count")
        print(f"Normal {name}: U(1,1) = {prefixes}, U(2,0) = {words}")


def main():
    require(sign(-6, 2, 9) == 0 and sign(6, -2, 9) == 0, "surd ties")
    # Two different prefixes meet only at a common closed endpoint.
    touching = [(0, 0, 1, 0), (1, 0, -1, 0), (1, 0, 1, 1), (2, 0, -1, 1)]
    require(max_prefixes(touching, 1) == 2, "endpoint convention")
    first_generation()
    second_generation()


if __name__ == "__main__":
    main()
