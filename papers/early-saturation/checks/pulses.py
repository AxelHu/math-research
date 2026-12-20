"""Exact finite checks for Early saturation in a three-map self-similar set.

Only Python's standard library is needed. All scalar tests use integers.
The small radix boxes below model exact column addition without wraparound.
"""

from collections import defaultdict
from functools import cache
from itertools import product


def add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def unit(d, index):
    return tuple(int(i == index) for i in range(d))


def cell_pattern():
    for label, matching in enumerate((((0, 1), (2, 3)),
                                      ((0, 2), (1, 3)),
                                      ((0, 3), (1, 2)))):
        for a, b in matching:
            yield add(unit(4, a), unit(4, b)), label


def tensor_pattern(k):
    for word in product(cell_pattern(), repeat=k):
        vector = tuple(entry for vector, _ in word for entry in vector)
        yield vector, sum(label for _, label in word) % 3


def check_convolution():
    cells = set()
    for z in product(range(3), repeat=4):
        t, u = z.count(2), z.count(1)
        if t == 2 or (t == 1 and u in (1, 2)) or (t == 0 and u == 2):
            cells.add(z)
    assert len(cells) == 54
    colors = {(x + 3*y + 23*z + 53*w) % 67 for x, y, z, w in cells}
    assert len(colors) == 54
    for k in (1, 2):
        cube = list(product((0, 1), repeat=4*k))
        counts = defaultdict(lambda: [0, 0, 0])
        inputs = list(tensor_pattern(k))
        for point, label in inputs:
            for offset in cube:
                counts[add(point, offset)][label] += 1
        support = set()
        for z, values in counts.items():
            assert max(values) - min(values) <= 1
            if max(values) != min(values):
                support.add(z)
                assert all(z[i:i+4] in cells for i in range(0, 4*k, 4))
        assert len(support) == 54 ** k
        for point, label in inputs:
            assert tuple(counts[point]) == unit(3, label)
        print(f"k={k}  input={len(inputs)}  union_support={len(support)}")


def check_selector():
    # Translation permits fixing the first w and the common v at zero.
    for s in range(1, 6):
        for h in range(s):
            y = unit(s, h)
            neighbors = set()
            for other_h in range(s):
                for delta in product((-1, 0, 1), repeat=s):
                    if sum(delta) % 2:
                        continue
                    other_y = add(tuple(2 * u for u in delta), unit(s, other_h))
                    if max(abs(a - b) for a, b in zip(y, other_y)) > 1:
                        continue
                    assert sum(y) == sum(other_y)
                    if y != other_y:
                        neighbors.add(other_y)
            assert len(neighbors) == 2 * (s - 1)
    print("selector s=1..5  PASS")


def check_rank():
    # A toy mixed-radix rank with a nontrivial lowest digit.
    cases = 0
    for n in (2, 5):
        r, s, m = 3, 2, 3
        span = n * (2 ** r + s + m)
        period = 3 * span
        for b in range(period - span + 1):
            for low in range(n):
                for shift in product((0, 1), repeat=r + s + m):
                    if not low and not any(shift):
                        continue
                    change = low + n * (
                        sum((2 ** i) * shift[i] for i in range(r))
                        + sum(shift[r:])
                    )
                    assert 0 < change < span
                    assert b < (b + change) % period
                    cases += 1
    print(f"nonzero rank changes={cases}  PASS")


def check_scalar_histories(shared_type):
    # Two different groups. An overlapping point of equal type may be
    # re-used exactly in the helper case. The other histories test a missed
    # opportunity at a data site which has already been written.
    d, radix, base = 8, 4, 8
    zero = (0,) * d
    cube = list(product((0, 1), repeat=d))
    positions = radix ** d

    def index(z):
        assert all(0 <= x < radix for x in z)
        return sum(x * radix ** i for i, x in enumerate(z))

    max_shift = index((1,) * d)
    denominator = base ** max_shift
    numerator = sum(base ** (max_shift - index(shift)) for shift in cube)

    @cache
    def value(nonzero):
        return sum(1 << (3*(positions - 1 - index(point))) for point in nonzero)

    def marker(group, label):
        local = next(point for point, role in cell_pattern() if role == label)
        return (0,)*(4*group) + local + (0,)*(4*(1-group))

    specifications = [
        (zero, 0),
        (zero, 1),
        (marker(0, shared_type), 1),
        (marker(1, shared_type), 0),
        (add(marker(0, 0), marker(1, 0)), 0),
        (add(marker(0, 0), marker(1, 0)), 1),
    ]
    jobs = []
    types = {}
    for start, group in specifications:
        job = {}
        for local, label in cell_pattern():
            offset = (0,)*(4*group) + local + (0,)*(4*(1-group))
            pos = add(start, offset)
            assert types.setdefault(pos, label) == label
            job[pos] = label
        jobs.append(job)
    assert set(jobs[2]) & set(jobs[3])
    assert {types[p] for p in set(jobs[2]) & set(jobs[3])} == {shared_type}

    ranks = [sum(next(iter(job))) for job in jobs]
    assert ranks == sorted(ranks)
    expected = None
    histories = 0
    final = set()
    for mask in product((0, 1), repeat=len(jobs)):
        used_data = [
            point for take, job in zip(mask, jobs) if take
            for point, label in job.items() if label
        ]
        if len(used_data) != len(set(used_data)):
            continue
        past = set()
        flipped = set()
        observations = []
        for take, job, rank in zip(mask, jobs, ranks):
            for pulse in (1, 2):
                baseline = {z for z, kind in types.items()
                            if sum(z) <= rank and kind == pulse}
                if take:
                    flipped.update(z for z in job if job[z] == pulse)
                current = baseline ^ flipped
                if take and pulse == 1:
                    current.update(z for z in job if job[z] == 0)
                potential = defaultdict(int)
                for point, kind in job.items():
                    for shift in cube:
                        z = add(point, shift)
                        potential[z] += (kind == 0) - (kind == pulse)
                a = {z for z, v in potential.items()
                     if int(v == 1) - take * v}
                assert not (a & current)
                observation = denominator * value(frozenset(a)) + numerator * (
                    value(frozenset(current)) + value(frozenset(past))
                )
                observations.append(observation)
                past = current
        if expected is None:
            expected = observations
        assert observations == expected
        assert past ^ {z for z, kind in types.items() if kind == 2} == set(used_data)
        final.add(frozenset(past))
        histories += 1
    assert histories == len(final)
    print(f"shared role={shared_type}  histories={histories}  "
          f"same exact observations, no forbidden letters, distinct terminal states")


if __name__ == "__main__":
    check_convolution()
    check_selector()
    check_rank()
    for role in range(3):
        check_scalar_histories(role)
    print("PASS")
