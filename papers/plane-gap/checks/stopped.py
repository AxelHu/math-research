"""Stopped words with unequal times, reflection, and an infinite rotation."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from math import exp, floor, fsum, log, prod


@dataclass(frozen=True)
class Sample:
    word: tuple
    time: int
    mass: Q
    x: Q
    y: Q
    a: Q
    b: Q
    sign: int

    def append(self, i):
        """Current map is (x+iy) + (a+ib) times z or its conjugate."""
        if i == 0:
            # Contraction 1/2, rotation with cosine 3/5.
            shift_x, shift_y = -1, 0
            a, b = Q(3, 10), Q(4, 10)
            sign, duration, mass = 1, 1, Q(1, 3)
        else:
            # Contraction 1/4, reflection in the real axis.
            shift_x, shift_y = 1, 1
            a, b = Q(1, 4), Q(0)
            sign, duration, mass = -1, 2, Q(2, 3)
        return Sample(self.word + (i,), self.time + duration, self.mass * mass,
                      self.x + self.a * shift_x - self.sign * self.b * shift_y,
                      self.y + self.b * shift_x + self.sign * self.a * shift_y,
                      self.a * a - self.sign * self.b * b,
                      self.b * a + self.sign * self.a * b,
                      self.sign * sign)


def enumerate_stops(starts):
    root = Sample((), 0, Q(1), Q(0), Q(0), Q(1), Q(0), 1)

    def visit(node, j, history):
        if j == len(starts):
            yield history
        elif node.time >= starts[j]:
            assert node.time <= starts[j] + 1
            yield from visit(node, j + 1, history + (node,))
        else:
            for letter in (0, 1):
                yield from visit(node.append(letter), j, history)

    histories = list(visit(root, 0, ()))
    assert sum(h[-1].mass for h in histories) == 1
    assert {h[-1].sign for h in histories} == {1, -1}
    return histories


def label(x, y, t, planar):
    if planar:
        return floor(x * 2**t), floor(y * 2**t)
    return floor(x * 2**t)


def verify(histories, starts, planar):
    n = len(starts) - 1
    weights = [h[-1].mass for h in histories]
    costs = [Q(1) for _ in histories]
    entropy_floor = float("inf")
    max_info = 0
    stages = []
    for j in range(n):
        parents = defaultdict(Q)
        children = defaultdict(Q)
        pairs = []
        for h in histories:
            old, new = h[j:j + 2]
            cell = label(new.x, new.y, starts[j + 1], planar)
            pairs.append((old.word, cell))
            parents[old.word] += h[-1].mass
            children[old.word, cell] += h[-1].mass
        conditional = defaultdict(float)
        for (word, _), mass in children.items():
            p = mass / parents[word]
            conditional[word] -= float(p) * log(p)
        entropy_floor = min(entropy_floor, min(conditional.values()))
        for i, (old, cell) in enumerate(pairs):
            ratio = parents[old] / children[old, cell]
            assert parents[old] == histories[i][j].mass
            max_info = max(max_info, log(ratio))
            costs[i] *= ratio
        stages.append(pairs)

    def target(z):
        if planar:
            return label(z.x, z.y, starts[-1], True)
        return floor((z.x + z.y / 16) * 2**starts[-1])

    buckets = defaultdict(lambda: defaultdict(list))
    for i, h in enumerate(histories):
        z = h[-1]
        coarse = label(z.x, z.y, starts[0], True)
        buckets[coarse][target(z)].append(i)
    event = []
    for candidates in buckets.values():
        def charge(indices):
            return sum(weights[i] * costs[i] for i in indices)
        event.extend(max(candidates.values(), key=charge))
    budget = 1
    for pairs in stages:
        allowed = defaultdict(set)
        for i in event:
            word, cell = pairs[i]
            allowed[word].add(cell)
        budget *= max(map(len, allowed.values()))
    observed = sum(weights[i] * costs[i] for i in event)
    assert 0 < observed <= budget

    d = entropy_floor - 1e-12
    assert 0 < d < max_info
    for j in range(1, 17):
        theta = j / (16 * max_info)
        mgf = fsum(float(p) * exp(theta * (n * d - log(c)))
                   for p, c in zip(weights, costs))
        assert mgf <= exp(n * (theta * max_info) ** 2) + 1e-10
        eps = 2 * theta * max_info**2
        tail = sum(p for p, c in zip(weights, costs) if log(c) <= n * (d - eps))
        assert float(tail) <= exp(-n * eps**2 / (4 * max_info**2)) + 1e-10
    name = "plane" if planar else "direction"
    print(f"{name} reports {len(weights)} stopped paths, {len(buckets)} coarse cells, "
          f"minimum entropy {entropy_floor:.6f}, charge {float(observed):.6f}, "
          f"budget {budget}")


if __name__ == "__main__":
    starts = [1, 4, 7, 10, 13]
    paths = enumerate_stops(starts)
    for planar in [True, False]:
        verify(paths, starts, planar)
