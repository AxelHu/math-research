"""Finite exact checks of the crossing law. The infinite construction is proved in paper.tex."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product


def paths(radius, w, z):
    """Outward paths of consecutive rare edges, stopping at the first exit."""
    for length in range(radius + 1):
        for arrows in product(("<", ">"), repeat=length):
            if length == radius:
                yield arrows, w**length
            else:
                yield arrows + ("T",), w**length * z
                if 1 - 2 * w > z:
                    yield arrows + ("X",), w**length * (1 - 2 * w - z)


def verify(radius, w, z):
    assert 0 < w < Q(1, 4) and 0 < z <= 1 - 2 * w
    sides = list(paths(radius, w, z))
    assert sum(prob for _, prob in sides) == 1
    gamma = Q(1, 100)
    tau, u = w**4, w**-3
    s = u**-2
    events = defaultdict(Q)
    # Keys: signed centre, number of crossing successes, final outcome.
    for (left, left_prob), (right, right_prob) in product(sides, repeat=2):
        edges = dict(enumerate(right))
        edges.update({-j - 1: arrow for j, arrow in enumerate(left)})
        occupied = set()
        crossing_centres = set()
        for centre in range(1 - len(left), len(right)):
            prob = left_prob * right_prob
            d = abs(centre)
            for step in range(1, radius - d + 1):
                first, last = centre - step, centre + step - 1
                pair = (edges[first], edges[last])
                if pair in ((">", "<"), ("T", "T")):
                    assert not occupied.intersection((first, last))
                    occupied.update((first, last))
                    if first < 0 <= last:
                        crossing_centres.add(centre)
                success = tau * (gamma if step == 1 else 1)
                if not first < 0 <= last:
                    if pair != (">", "<"):
                        break
                    prob *= success * u
                    continue
                k = step - d - 1
                if pair == (">", "<"):
                    events[centre, k, "failure"] += prob * (1 - success)
                    prob *= success
                else:
                    if pair == ("T", "T"):
                        events[centre, k, "terminal"] += prob
                    elif k:
                        events[centre, k, "bare"] += prob
                    break
        assert len(crossing_centres) <= 1
    checked = 0
    for centre in range(-radius, radius + 1):
        d = abs(centre)
        for k in range(radius - 2 * d):
            mass = (gamma * u**-d if d else 1) * s**k
            if k and not d:
                mass *= gamma
            failure = w**2 - (gamma if not k and not d else 1) * s
            assert events[centre, k, "failure"] == mass * failure
            assert events[centre, k, "terminal"] == mass * z**2
            assert events[centre, k, "bare"] == (mass * (1 - w**2 - z**2) if k else 0)
            checked += 1
    assert len(events) == 3 * checked
    print(f"w={w} z={z} radius={radius}: {len(sides)**2} path pairs, "
          f"{3 * checked} exact mass comparisons")


if __name__ == "__main__":
    verify(6, Q(1, 32), Q(15, 16))
    verify(6, Q(1, 32), Q(15, 16) - Q(1, 512))
