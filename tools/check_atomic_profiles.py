"""Reproduce finite checks for preprint 242 with Python's standard library.

Run python3 tools/check_atomic_profiles.py without optimization. Arithmetic on
word supports, masses, rank cuts, thresholds and the integer kernel is exact.
Direct Fourier sums, costs, chord lengths and exponentials use binary64.
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, exp, floor, fsum, isclose, log, log2, pi
from cmath import exp as cexp


def close(x, y):
    return isclose(x, y, rel_tol=3e-11, abs_tol=5e-13)


def character(x):
    return cexp(2j * pi * float(x))


def orbits(b, mass):
    """Return all permutation cycles and verify invariance in rational arithmetic."""
    left = set(mass)
    while left:
        start = left.pop()
        cycle = [start]
        x = (b * start) % 1
        while x != start:
            left.remove(x)
            assert mass[x] == mass[start]
            cycle.append(x)
            x = (b * x) % 1
        yield cycle


def spectrum(b, mass):
    """Evaluate each cycle DFT and pool squared norms at equal eigenvalues."""
    energies = defaultdict(float)
    phases = {}
    for cycle in orbits(b, mass):
        d = len(cycle)
        if d not in phases:
            phases[d] = [cexp(-2j * pi * j / d) for j in range(d)]
        u = [character(x) for x in cycle]
        for j in range(d):
            coefficient = sum(z * phases[d][i*j % d] for i, z in enumerate(u)) / d
            energies[Q(j, d)] += float(d * mass[cycle[0]]) * abs(coefficient)**2
    assert close(fsum(energies.values()), 1)
    return sorted(energies.values(), reverse=True)


def words(b, n, k):
    den = b**n - 1
    points = {Q(sum(b**i for i in s), den) for s in combinations(range(n), k)}
    assert len(points) == comb(n, k)
    assert all(0 < x < 1 and (b * x) % 1 in points for x in points)
    assert all((b**n * x) % 1 == x for x in points)
    assert sum(points) / len(points) == Q(k, n * (b - 1))
    energy = fsum(abs(character(x)-1)**2 for x in points) / len(points)
    assert energy <= (2*pi/(b-1))**2 * k/n + 1e-12
    return points


def check_mixture(b, m, levels, kind):
    ns = [m * 2**j for j in range(levels)]
    a = [min(1, Q(1+j, m)) for j in range(levels)]
    ks = [max(1, m // (2*(j+1))) for j in range(levels)]
    if kind == "overlap":
        ks = [n // 4 for n in ns]
    # The budget jumps immediately after selected ranks n_j-1.
    if kind == "flat":
        z = [Q(1)] * levels
    elif kind == "cut":
        z = [Q(1, 3) if j == 0 else Q(0) for j in range(levels)]
    else:
        z = [Q(1, (j+2)**2) for j in range(levels)]
    z.append(Q(0))
    C = Q(40, (b-1)**2)  # rational majorant for 4*pi^2/(b-1)^2
    raw = []
    for j, (n, k) in enumerate(zip(ns, ks)):
        w = n * a[j] if kind != "overlap" else Q(n, k)
        raw.append(w * (z[j] - z[j+1]) / C)
    p = [v / max(1, sum(raw)) for v in raw]
    assert sum(p) <= 1
    total = defaultdict(Q)
    if sum(p) < 1:
        total[Q(0)] = 1 - sum(p)
    overlap = 0
    short_periods = 0
    for j, (n, k) in enumerate(zip(ns, ks)):
        assert p[j] * C * k / n <= z[j] - z[j+1]
        if not p[j]:
            continue
        pts = words(b, n, k)
        overlap += len(pts.intersection(total))
        if n % 2 == 0:
            short_periods += sum((b**(n//2) * x) % 1 == x for x in pts)
        if kind != "overlap":
            assert a[j] * k <= 1 and 2*k <= m
            assert log(len(pts)) >= m/8
        for x in pts:
            total[x] += p[j] / len(pts)
    assert sum(total.values()) == 1
    if kind == "overlap":
        assert overlap and short_periods
    else:
        profile = sum(a[j]*n*z[j] for j, n in enumerate(ns))
        assert sum(p) >= min(1, profile / (2*C))
        keep = floor(exp(m/16))
        missed = 1 - sum(sorted(total.values(), reverse=True)[:keep])
        assert float(missed) >= (1-exp(-1/8)) * float(sum(p)) - 1e-13
    energies = spectrum(b, total)
    assert len(energies) <= ns[-1]
    for r in range(1, ns[-1]+1):
        j = next((i for i, n in enumerate(ns) if r < n), levels)
        prev = 1 if not j else ns[j-1]
        assert prev <= r
        cutoff = fsum(float(y)*abs(character(x)-1)**2 for x, y in total.items()
                      if (b**prev * x) % 1 != x)
        cap = C * sum(p[i] * Q(ks[i], ns[i]) for i in range(j, levels))
        assert cap <= z[j]
        assert fsum(energies[r:]) <= cutoff + 2e-12
        assert cutoff <= float(cap) + 2e-12
    weights = sorted(total.values(), reverse=True)
    for t in (0, 0.25, 1, 2, 3, 5, 8, 12):
        tail = 1 - sum(weights[:floor(exp(t))])
        prob1 = sum(y for y in weights if float(y) < exp(-t))
        prob2 = sum(y for y in weights if float(y) < exp(-2*t))
        assert tail <= prob1 and float(prob2-tail) <= exp(-t) + 1e-13
    return len(total), overlap, short_periods, ns[-1]


def check_words():
    tested = []
    for b in (2, 3, 5):
        for m, levels in ((2, 5), (3, 4), (6, 3), (9, 3), (12, 2)):
            for kind in ("decreasing", "cut", "flat"):
                tested.append(check_mixture(b, m, levels, kind))
        tested.append(check_mixture(b, 4, 3, "overlap"))
    totals = [sum(col) for col in zip(*tested)]
    assert totals[1] > 0 and totals[2] > 0
    print(f"Mixtures: {len(tested)}, atoms counted by law: {totals[0]}, "
          f"overlaps: {totals[1]}, shorter periods: {totals[2]}, ranks: {totals[3]}")


def check_grids():
    cases = 0
    for b in range(2, 8):
        for m in range(1, 5):
            d = b**m - 1
            for phase in range(b-1):
                offset = Q(phase, b-1)
                pts = {(i+offset)/d for i in range(d)}
                assert len(pts) == d
                assert {(b*x) % 1 for x in pts} == pts
                assert {(b**m * x - x) % 1 for x in pts} == {offset}
                energies = spectrum(b, {x: Q(1, d) for x in pts})
                assert fsum(energies[m:]) < 1e-20
                assert len(energies) >= m and energies[m-1] > 1e-6
                cases += 1
    # A genuinely off-grid example with exactly four active frequencies.
    support = {Q(1, 3), Q(2, 3), Q(1, 7), Q(2, 7), Q(4, 7)}
    pts = {x: Q(1, 5) for x in support}
    frequencies = spectrum(2, pts)
    assert len(frequencies) == 4 and min(frequencies) > 1e-6
    assert len({(15*x) % 1 for x in pts}) > 1
    assert len(pts) <= 2*(2**3-1)
    print(f"Shifted grids: {cases}, including m=1 and all allowed phases")


def check_code_volumes():
    """Count short strings exactly by multiplying truncated integer polynomials."""
    cases = 0
    maximum = 27
    for n in (1, 2, 3, 7, 11, 19):
        counts = [1] + [0] * (maximum-1)
        exponent = Q(0)
        for j in range(10):
            block = n * 2**j
            exponent += Q(8 * block, 16**(j+1))
            assert exponent < n
            updated = [0] * maximum
            for k in range(min(block, (maximum-1)//(j+1)) + 1):
                weight = k * (j+1)
                scale = comb(block, k) * 8**k
                for cost in range(maximum-weight):
                    updated[cost + weight] += scale * counts[cost]
            counts = updated
            for budget in range(1, maximum+1):
                # Stronger than the target for these finite tests since e>2.
                assert sum(counts[:budget]) <= 16**budget * 2**n
                cases += 1
    print(f"Short-string volume bounds checked exactly: {cases}")


def bits(n, k):
    return k * (1 + log(n/k)) if k else 0


def check_costs():
    # The last two costs have positive value at zero. The last has jumps.
    costs = ((lambda x: x**0.5, 2), (lambda x: x, 2), (lambda x: x**2, 4),
             (lambda x: x*log(exp(1)+x), 4), (lambda x: 1+x, 2),
             (lambda x: 2**floor(log2(1+x)), 2))
    count = 0
    for phi, D in costs:
        for K, stages in ((1, 5), (3, 4)):
            ns = [K * 2**j for j in range(stages)]
            table = [[bits(n, i) for i in range(n+1)] for n in ns]
            weights = [max(phi(row[k])/k for k in range(1, len(row))) for row in table]
            for first, second in zip(weights, weights[1:]):
                assert first <= second + 1e-12 and second <= D * first + 1e-12
            for q in product(*(range(n+1) for n in ns)):
                lengths = [row[k] for row, k in zip(table, q)]
                L = fsum(lengths)
                paid = fsum(w*k for w, k in zip(weights, q))
                assert phi(L) <= D**3 * (phi(1) + 16*paid) + 1e-10
                if L > 8:
                    a = L/8
                    slack = [min(n, a*a/n) for n in ns]
                    assert fsum(slack) <= 6*a + 1e-10
                    for n, h, w, k, r in zip(ns, lengths, weights, q, slack):
                        assert phi(L)*(h-r) <= 4*L*D**3*w*k + 1e-8
                        if n > a and k:
                            u = log(exp(1)*n/a)
                            assert h <= 2*k*u + a*a/n + 1e-10
                count += 1
    # A single string may have auxiliary mass far below the decoded mass.
    # Correct events with q <= p must use their total probability, once.
    for scale in (4, 16, 80, 400):
        p = Q(1)
        q = Q(1, 2**scale)
        assert p > 2 * q
        assert p * (1 + max(0, log(float(q/p)))) == 1
    print(f"Doubling-cost vectors: {count}, including step costs and positive Phi(0)")


def check_critical():
    for j in range(1, 1025):
        value = sum(min(2**h, 1+j-h) for h in range(1, j+1))
        assert j*j <= 8*value and 2*value <= j*(j+1)
    # Change the order of summation in the dyadic budget with exact weights.
    for length in (1, 3, 12, 65):
        z = [Q(1, (j+1)**2 * 2**j) for j in range(length+1)]
        kernel = [sum(min(2**h, 1+j-h) for h in range(1, j+1))
                  for j in range(length+1)]
        lhs = sum(2**h * sum(min(Q(1), Q(1+j-h, 2**h))*2**j*z[j]
                              for j in range(h, length+1))
                  for h in range(1, length+1))
        assert lhs == sum(2**j * z[j] * kernel[j] for j in range(1, length+1))
    print("Critical Shannon kernel: 1024 exact bounds and 4 exact sum rearrangements")


def check_optimizer():
    # Enumerate modest sizes and compare with continuous log-scale asymptotics.
    for theta in (0.5, 1, 2):
        predicted = theta**theta / (1+theta)**(1+theta)
        n = 100000
        value, k = max(((1+log(n/i))*log(exp(1)+bits(n, i))**theta, i)
                       for i in range(1, n+1))
        assert 1 < k < n//2
        # At large log n we can work directly in log k without evaluating n.
        L = 100000
        def objective(u):
            h = 1 + (1-u)*L
            log_hamming = u*L + log(h)
            return h * (log_hamming + log(1+exp(1-log_hamming)))**theta / L**(1+theta)
        optimum, u = max((objective(i/12000), i/12000) for i in range(12001))
        assert abs(u - theta/(1+theta)) < 0.001
        assert abs(optimum/predicted - 1) < 0.001
        print(f"theta={theta:g}: k({n})={k}, W({n})={value:.7f}, "
              f"large-scale log fraction={u:.6f}, normalized ratio={optimum/predicted:.6f}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_words()
    check_grids()
    check_code_volumes()
    check_costs()
    check_critical()
    check_optimizer()
    print("PASS preprint 242")
