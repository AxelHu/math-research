"""Exact finite checks for Conditional supports and critical slices.

Run with Python 3.10 or later. No third-party imports, files or network.
These tests concern finite constants, digit conventions and posterior
inequalities. The limiting and analytic arguments are in the paper.
"""
from fractions import Fraction as Q
from itertools import product


def require(condition: bool, name: str) -> None:
    if not condition:
        raise AssertionError(name)


def planar_constants() -> None:
    corner_squared = 2 * Q(2, 5) ** 2
    corner_radius = Q(1, 3)
    fifth_radius = Q(1, 20) + Q(1, 100)
    lower = Q(1, 20) - 2 * Q(1, 100)
    upper = Q(1, 20) + 2 * Q(1, 100)
    require(corner_squared < (1 - corner_radius) ** 2, "boundary")
    require(corner_squared > (corner_radius + fifth_radius) ** 2, "inner gap")
    require(2 * corner_radius < Q(4, 5), "corner separation")
    require(0 < lower <= upper < 1, "last secants")
    weights = [Q(99, 400)] * 4 + [Q(1, 100)]
    require(sum(weights) == 1, "probability")
    for weight, slope in zip(weights, [corner_radius] * 4 + [lower]):
        require(weight**5 < slope**6, "6/5 mass exponent")
    require(3**6 < 4**5, "smooth series")
    radius = Q(6, 5)
    shifts = [-Q(4, 5), Q(0), Q(4, 5)]
    images = [(t - radius / 3, t + radius / 3) for t in shifts]
    require(images[0][0] == -radius and images[-1][1] == radius, "sum extremes")
    for left, right in zip(images, images[1:]):
        require(left[1] == right[0], "sum tiling")


def check_exits(depth: int) -> int:
    intervals = [(Q(0), Q(1))]
    visited = 0
    for n in range(depth):
        following = []
        loss = Q(1, 2 ** (n + 2))
        for left, right in intervals:
            length = right - left
            gap = length * loss / 3
            width = length * (1 - loss) / 4
            midpoint = (left + right) / 2
            gamma = gap / 4
            children = []
            for j in range(4):
                base = left + j * (width + gap)
                children.append((base, base + width))
            require(children[-1][1] == right, "child endpoints")
            require(width <= Q(1, 4 ** (n + 1)), "diameter")
            require(children[1][1] < midpoint - gamma, "left gap")
            require(midpoint + gamma < children[2][0], "right gap")
            following.extend(children)
            visited += 1
        intervals = following
        require(sum(b - a for a, b in intervals) > Q(1, 2), "volume")
    return visited


def cube_address(digits: tuple[int, ...], q: int) -> tuple[int, ...]:
    sums = [0] * q
    columns = [0] * q
    total = 0
    for index, digit in enumerate(digits):
        col = index % q
        odd = (total - sums[col]) % 2
        out = 2 - digit if odd else digit
        columns[col] = 3 * columns[col] + out
        sums[col] += digit
        total += digit
    return tuple(columns)


def check_ternary(q: int, rows: int) -> int:
    size = 3**rows
    seen = set()
    previous = None
    for digits in product(range(3), repeat=q * rows):
        current = cube_address(digits, q)
        require(current not in seen, "triangular bijection")
        require(all(0 <= a < size for a in current), "box")
        if previous is not None:
            difference = sum(abs(a - b) for a, b in zip(previous, current))
            require(difference == 1, "adjacent level cells")
        seen.add(current)
        previous = current
    require(len(seen) == size**q, "all cells")
    return len(seen)


def check_overlap() -> tuple[int, int]:
    """A finite mass model with coincident and overlapping address images."""
    points = range(57)
    targets = range(19)
    cells = list(range(16)) + [3, 8, 8]
    raw = []
    for w, start in enumerate(cells):
        for x in range(3 * start, 3 * start + 12):
            raw.append((w, x, 1 + ((w + 2) * (x + 1) ** 2) % 23))
    total = sum(v for _, _, v in raw)
    addresses = [(w, x, Q(v, total)) for w, x, v in raw]
    observations = {x: (x * x + 3 * x + 1) % len(targets) for x in points}
    source = {x: sum(v for _, z, v in addresses if z == x) for x in points}
    output = {y: sum(source[x] for x in points if observations[x] == y)
              for y in targets}
    unit = Q(1, len(targets))
    upper_hits = 0
    lower_hits = 0
    for w, start in enumerate(cells):
        cell = range(3 * start, 3 * start + 12)
        region = [x for x in points if min(abs(x - z) for z in cell) <= 2]
        cmass = sum(v for j, _, v in addresses if j == w)
        mass = sum(source[x] for x in region)
        nu = {y: sum(v for j, x, v in addresses
                     if j == w and observations[x] == y) / cmass for y in targets}
        region_image = {y: sum(source[x] for x in region if observations[x] == y)
                        for y in targets}
        norm_squared = sum(v * v / unit for v in nu.values())
        for M in [Q(6, 5), Q(2), Q(4), Q(8), Q(16)]:
            bad = [y for y in targets if M * mass <= region_image[y] / unit]
            require(M * len(bad) * unit <= 1, "Markov on the larger region")
            require(M * sum(nu[y] for y in bad) ** 2 <= norm_squared, "Lp lift")
            upper_hits += int(any(nu[y] for y in bad))
        W = {observations[x] for x in region}
        output_mass = sum(output[y] for y in W)
        for epsilon in [Q(1, 4), Q(1, 2), Q(3, 4)]:
            bad = [y for y in W if output[y] and
                   region_image[y] * output_mass < epsilon * mass * output[y]]
            cost = sum(region_image[y] for y in bad)
            require(cost <= epsilon * mass, "reverse posterior")
            lower_hits += int(cost > 0)
    require(upper_hits > 0 and lower_hits > 0, "nontrivial events")
    return upper_hits, lower_hits


if __name__ == "__main__":
    planar_constants()
    print("PASS planar branch geometry, weights and interval tiling")
    print("PASS central exits", check_exits(7))
    print("PASS ternary bijections and adjacency",
          [check_ternary(q, max(2, 8 // q)) for q in range(1, 6)])
    print("PASS overlapping posterior tests, nonempty event counts", check_overlap())
