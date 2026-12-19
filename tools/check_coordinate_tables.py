"""Independent finite checks for the projection manuscript. Python 3 standard library."""
from decimal import Decimal, localcontext
from itertools import product
from math import exp, fsum, inf, log
from pathlib import Path


def partitions(m, bound):
    """One representative of each unordered vector of positive multiplicities."""
    if m == 0:
        yield ()
        return
    for first in range(1, min(m, bound) + 1):
        for rest in partitions(m - first, first):
            yield (first,) + rest


def shannon(counts):
    total = sum(counts)
    return log(total) - fsum(n * log(n) for n in counts if n) / total


def pressure(counts, t):
    if t == 1:
        return log(max(counts) / sum(counts))
    total = sum(counts)
    return (1 - t) * log(fsum((n / total) ** (t / (1 - t)) for n in counts if n))


def check_extraction(limit):
    rows = subrows = tests = 0
    worst = (-inf, None)
    for m in range(1, limit + 1):
        for counts in partitions(m, m):
            rows += 1
            candidates = []
            for sub in product(*(range(n + 1) for n in counts)):
                if sum(sub) == 0:
                    continue
                subrows += 1
                candidates.append((shannon(sub), log(sum(sub) / m)))
            for j in range(17):
                t = j / 16
                tests += 1
                best = max((1 - 2 * t) * h + t * weight for h, weight in candidates)
                gap = pressure(counts, t) - best
                assert -2e-12 <= gap <= log(2 * m.bit_length()) + 2e-12
                if t < 1:
                    q = t / (1 - t)
                    assert gap <= log(1 + q * log(m)) / (1 + q) + 2e-12
                    descending = sorted(counts, reverse=True)
                    height = max(log(i + 1) + q * log(c) for i, c in enumerate(descending))
                    assert height <= (1 + q) * best + q * log(m) + 2e-12
                    if q != 1 and q != 0:
                        overhead = q - log(1 - q) if q < 1 else 1 + log(q / (q - 1))
                        assert (1 + q) * best + q * log(m) <= height + overhead + 2e-12
                if t in (0, 0.5, 1):
                    assert abs(gap) < 2e-12
                if gap > worst[0]:
                    worst = (gap, (counts, t))
    print("Extraction through M =", limit, "multiplicities =", rows, "subtables =", subrows)
    print("weighted tests =", tests, "largest observed gap =", worst)


def check_caps():
    """Test all half-integral, monotone, 1-Lipschitz profiles in 3 coordinates."""
    d, full = 3, 7
    bits = [1 << i for i in range(d)]
    sets = range(1 << d)
    profiles = checks = 0
    for total in range(1, 2 * d):
        ranges = [range(max(0, total - 2 * (d - a.bit_count())),
                        min(total, 2 * a.bit_count()) + 1) for a in sets]
        for z in product(*ranges):
            if any(not 0 <= z[a | i] - z[a] <= 2 for i in bits for a in sets):
                continue
            profiles += 1
            caps = []
            for a in sets:
                cap = [min(total, 2 * b.bit_count(), z[a] + 2 * (b & ~a).bit_count())
                       for b in sets]
                assert cap[a] == z[a] and cap[full] == total
                assert all(cap[b] >= z[b] for b in sets)
                assert all(cap[b] + cap[c] >= cap[b & c] + cap[b | c]
                           for b in sets for c in sets)
                caps.append(cap)
                checks += 1
            assert all(min(cap[b] for cap in caps) == z[b] for b in sets)
    print("Upper extensions d = 3, half-integral profiles =", profiles, "extensions =", checks)


def example(n):
    c = 1 << n
    with localcontext() as ctx:
        ctx.prec = 2 * n + 64
        m = int(Decimal(c ** 4) / Decimal(c).ln())
    total = c ** 4 + 2 * m
    logn, logc, logm = log(total), log(c), log(m)
    assert total > 14 * (c ** 3 + m)
    masses = (c ** 4 / total, m / total, m / total)
    costs = (logn - logc, logn, logn - logm)

    def dim(q):
        if q == inf:
            return min(costs) / logn
        if q == 1:
            return fsum(w * x for w, x in zip(masses, costs)) / logn
        terms = [log(w) + (1 - q) * x for w, x in zip(masses, costs)]
        height = max(terms)
        return (height + log(fsum(exp(t - height) for t in terms))) / ((1 - q) * logn)

    assert abs(dim(0) - log(c ** 3 + m + 1) / logn) < 1e-12
    assert abs(dim(1) - (1 - (masses[0] * logc + masses[2] * logm) / logn)) < 1e-12
    fixed = [dim(q) for q in (0, .5, 1, 2, inf)]
    moving = [dim(1 + theta * log(logc) / logn) for theta in (-8, -4, -2, 1, 4 / 3, 2, 4)]
    assert all(0 <= y <= x + 1e-12 for x, y in zip(fixed, fixed[1:]))
    return [str(n)] + [f"{v:.9f}" for v in fixed + moving]


if __name__ == "__main__":
    check_extraction(14)
    check_caps()
    with Path("quarter-turn.tsv").open("w") as out:
        print("log2(c)\tq0\tq0.5\tq1\tq2\tqInf\tth-8\tth-4\tth-2\tth1\tth4/3\tth2\tth4", file=out)
        for n in (32, 64, 128, 256, 512, 1024, 2048):
            result = example(n)
            print(*result, sep="\t", file=out)
            print(*result[:6])
    print("PASS")
