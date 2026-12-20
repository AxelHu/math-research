"""Finite checks for selected information. Run with the Python standard library."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import exp, fsum, log, prod, sqrt


def posterior():
    """Check every nonempty event on a nonuniform eight-point law."""
    p = [3, 0, 7, 4, 1, 8, 2, 6]
    labels = [[i >> (3 - j) for i in range(8)] for j in range(4)]
    totals = [histogram(p, cells) for cells in labels]
    trials = 0
    largest = 0.0
    for mask in range(1, 256):
        a = [p[i] if mask & (1 << i) else 0 for i in range(8)]
        if sum(a) == 0:
            continue
        hits = [histogram(a, cells) for cells in labels]
        support = [i for i in range(8) if a[i]]
        logs = {
            i: [log(hits[j][cells[i]] / totals[j][cells[i]])
                for j, cells in enumerate(labels)]
            for i in support
        }
        # Conditional reciprocal posterior, with vanishing children allowed.
        for j in range(3):
            for parent in hits[j]:
                if hits[j][parent] == 0:
                    continue
                seen = sum(totals[j + 1][child] for child in hits[j + 1]
                           if child >> 1 == parent and hits[j + 1][child] > 0)
                assert seen <= totals[j][parent]
        for seed in range(9):
            def increment(i, j):
                w = ((labels[j][i] + 2 * j + seed) * (seed + 1)) % 7
                return (w / 6) * (logs[i][j + 1] - logs[i][j])

            value = fsum(a[i] * ((increment(i, 0) + increment(i, 1)) ** 2
                                 + increment(i, 2) ** 2) for i in support) / sum(a)
            bound = 160 * sqrt(sum(p) / sum(a))
            assert value <= bound + 1e-12
            largest = max(largest, value / bound)
            trials += 1
    print(f"posterior tests {trials}, largest ratio to the bound {largest:.8g}")


def histogram(masses, labels):
    result = Counter()
    for m, label in zip(masses, labels):
        result[label] += m
    return result


def compare(left, right, tolerance=1e-9):
    assert abs(left - right) <= tolerance, (left, right)


def shifted_words():
    """Enumerate the uniform origin, with exact conditional cell weights."""
    base = 16
    weights = [(1, 3, 7), (2, 5, 1), (1, 4, 3), (3, 2, 7)]
    offsets = [(1, 3), (2, 4), (4, 5), (7, 12)]
    words = list(product(range(3), repeat=len(weights)))
    weight = [prod(row[a] for row, a in zip(weights, word)) for word in words]
    total = sum(weight)
    points = [tuple(sum(a * v[j] for a, v in zip(word, offsets)) % base
                    for j in (0, 1)) for word in words]
    view = [(0, 0), (2, 0), (2, 2), (4, 2), (4, 4)]
    shifts = list(product(range(base), repeat=2))
    selected = (0, 2)
    scores = [[0.0, 0.0] for _ in words]
    fixed = [[[0.0, 0.0] for _ in words] for _ in weights]
    records = []
    for r, s in shifts:
        labels = [[(((x + r) % base) >> (4 - u), ((y + s) % base) >> (4 - v))
                   for x, y in points] for u, v in view]
        totals = [histogram(weight, cells) for cells in labels]
        records.append((labels, totals))
        for k, j in enumerate(selected):
            for i in range(len(words)):
                info = log(totals[j][labels[j][i]] / totals[j + 1][labels[j + 1][i]])
                scores[i][k] += info / len(shifts)
        for d in range(len(weights)):
            tags = [[(word[d], cell) for word, cell in zip(words, row)] for row in labels]
            cond = [histogram(weight, row) for row in tags]
            for k, j in enumerate(selected):
                for i in range(len(words)):
                    info = log(cond[j][tags[j][i]] / cond[j + 1][tags[j + 1][i]])
                    fixed[d][i][k] += info / len(shifts)

    def mean(f):
        return fsum(w * f(i) for i, w in enumerate(weight)) / total

    for d in range(len(weights)):
        common = {}
        for i, word in enumerate(words):
            rest = word[:d] + word[d + 1:]
            if rest in common:
                for x, y in zip(common[rest], fixed[d][i]):
                    compare(x, y)
            common[rest] = fixed[d][i]
    variance = sum(mean(lambda i: scores[i][k] ** 2) - mean(lambda i: scores[i][k]) ** 2
                   for k in range(len(selected)))
    cost = sum(mean(lambda i: (scores[i][k] - by_word[i][k]) ** 2)
               for by_word in fixed for k in range(len(selected)))
    upper = 160 * sum(sqrt(a / sum(row)) for row in weights for a in row)
    assert 0 < variance <= cost + 1e-9 <= upper
    print(f"origin tests {len(shifts)}, words {len(words)}, occupied points {len(set(points))}")
    print(f"variance {variance:.8f}, coordinate comparison {cost:.8f}, bound {upper:.8f}")

    # Choose a different extremal strip in each unshifted coarse cell.
    coarse = defaultdict(list)
    for i, (x, y) in enumerate(points):
        coarse[x // 8, y // 8].append(i)
    event = []
    for indices in coarse.values():
        def test(i, t):
            x, y = points[i]
            return x - y // 3 == t

        def candidate(t):
            return [i for i in indices if test(i, t)]

        def value(subset):
            return fsum(weight[i] * exp(sum(scores[i])) for i in subset)

        event.extend(max((candidate(t) for t in range(-base, base)), key=value))
    averages = []
    budgets = []
    for labels, totals in records:
        budget = 1
        for j in selected:
            children = defaultdict(set)
            for i in event:
                children[labels[j][i]].add(labels[j + 1][i])
            budget *= max(map(len, children.values()))
        value = sum(Fraction(weight[i], total) * prod(
            Fraction(totals[j][labels[j][i]], totals[j + 1][labels[j + 1][i]])
            for j in selected) for i in event)
        assert value <= budget
        averages.append(value)
        budgets.append(budget)
    lhs = fsum(weight[i] * exp(sum(scores[i])) for i in event) / total
    rhs = sum(averages) / len(shifts)
    assert 0 < lhs <= float(rhs) + 1e-9
    print(f"strip cost {lhs:.8f}, mean exact charge {float(rhs):.8f}, "
          f"largest branching budget {max(budgets)}")


if __name__ == "__main__":
    posterior()
    shifted_words()
