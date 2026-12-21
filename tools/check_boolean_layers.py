"""Finite checks for Boolean layers. Python 3, standard library only.

The asymptotic results are proved in the manuscript. The integer
enclosures below check the finite profiles, and the last diagnostics
are floating-point comparisons only.
"""
from fractions import Fraction
from math import comb, exp, fsum, isqrt, log, sqrt


LIMIT = 384
SCALE = 10**1400
SIZES = (16, 32, 64, 127, 128, 255, 256, 383, 384)


def beta(a, b):
    return Fraction(1, (a + b - 1) * comb(a + b - 2, a - 1))


def check_log_moments(limit=32, order=7):
    """Expand (1-x)^(k-i-1), and independently multiply the factors."""
    tested = 0
    for k in range(2, limit + 1):
        coeffs = [Fraction(1)] + [Fraction(0)] * order
        for i in range(k - 1, 0, -1):
            for j in range(1, order + 1):
                coeffs[j] += coeffs[j - 1] / i
            for j, coefficient in enumerate(coeffs):
                integral = sum(
                    Fraction((-1)**r * comb(k - i - 1, r), (i + r)**(j + 1))
                    for r in range(k - i)
                )
                assert integral == coefficient * beta(i, k - i)
                tested += 1
    print(f"Exact beta moments before the common log shift: {tested}.")


def check_positive_basis(limit=32, components=8):
    """Integrate each polynomial basis density using rational arithmetic."""
    tested = 0
    for r in range(1, components + 1):
        coefficients = [
            Fraction(-(2*r + 1) * comb(2*r, j) * (-2)**j, 2*r)
            for j in range(1, 2*r + 1)
        ]
        for k in range(2, limit + 1):
            layers = []
            for i in range(1, k):
                w = sum(c * beta(i + j, k - i)
                        for j, c in enumerate(coefficients, start=1))
                assert w > 0
                layers.append(comb(k, i) * w)
                tested += 1
            assert layers == layers[::-1]
            for left, right in zip(layers[:k//2 - 1], layers[1:k//2]):
                assert (left == right if r == 1 else left > right)
    print(f"Exact positive-basis layer integrals: {tested}.")


def next_profile(k, values, squares):
    """Use the odd and even recursions of preprint 187.

    The intervals are integer multiples of 1/SCALE. The alternating
    sum is accumulated with the appropriate endpoints for each sign.
    """
    lo = hi = 0
    coefficient = 1
    inputs = values if k % 2 else squares
    for j in range(1, k):
        coefficient = -coefficient * (k + 1 - j) // j
        left, right = inputs[j]
        if coefficient < 0:
            left, right = right, left
        lo += coefficient * left
        hi += coefficient * right
    if k % 2 == 0:
        low_rad, high_rad = SCALE - 2*hi, SCALE - 2*lo
        assert 0 <= low_rad <= high_rad
        lo = SCALE + isqrt(SCALE * low_rad)
        hi = SCALE + isqrt(SCALE * high_rad) + 1
    return lo // 2, -((-hi) // 2)


def certified_rows():
    """Reverse Pascal recursion, one row at a time, without a matrix."""
    values = [(0, 0), (0, 0)]
    squares = values.copy()
    row = [(0, 0)]
    tested = 0
    saved = {}
    for k in range(2, LIMIT + 1):
        lo, hi = next_profile(k, values, squares)
        assert values[-1][1] < lo <= hi
        row.append((lo - values[-1][1], hi - values[-1][0]))
        values.append((lo, hi))
        squares.append((lo**2 // SCALE, (hi**2 + SCALE - 1) // SCALE))
        for i in range(k - 2, 0, -1):
            a, b = row[i]
            c, d = row[i + 1]
            row[i] = a - d, b - c
        mass_lo = mass_hi = 0
        previous_lo = None
        for i in range(1, k):
            a, b = row[i]
            c, d = row[k - i]
            assert 0 < a <= b and max(a, c) <= min(b, d)
            assert (b - a) * 10**50 < a
            count = comb(k, i)
            mass_lo += count * a
            mass_hi += count * b
            if i <= k // 2:
                if previous_lo is not None:
                    assert previous_lo > count * b
                previous_lo = count * a
            tested += 1
        assert max(mass_lo, 2*lo) <= min(mass_hi, 2*hi)
        if k in SIZES:
            h = (lo + hi) / (2 * SCALE)
            weights = [(a + b) / (2 * SCALE) for a, b in row[1:]]
            saved[k] = h, weights
    print(f"Boolean intervals: {tested} layers, 2 <= k <= {LIMIT}.")
    print("Positive with relative widths below 1e-50. Symmetry and")
    print("normalization enclosures overlap. Strict decrease to the middle.")
    return saved

def probabilities(log_weights):
    largest = max(log_weights)
    weights = [exp(value - largest) for value in log_weights]
    total = fsum(weights)
    return [value / total for value in weights]


def total_variation(left, right):
    return fsum(abs(a - b) for a, b in zip(left, right)) / 2


def compare(k, h, weights):
    indices = range(1, k)
    counts = [comb(k, i) for i in indices]
    masses = [n * w for n, w in zip(counts, weights)]
    probabilities_i = [m / (2*h) for m in masses]
    assert abs(fsum(probabilities_i) - 1) < 1e-13
    logs = [log(w/(2*h)) for w in weights]
    log_counts = [log(n) for n in counts]
    shannon = -fsum(p * z for p, z in zip(probabilities_i, logs))
    by_layers = fsum(p * (log_n - log(p))
                     for p, log_n in zip(probabilities_i, log_counts))
    assert abs(shannon - by_layers) < 1e-11
    second = fsum(m*w for m, w in zip(masses[1:-1], weights[1:-1]))
    singleton = 2*k*weights[0]**2
    hierarchy = 2*k*second/singleton

    def tilted(q):
        return probabilities([n + q*v for n, v in zip(log_counts, logs)])

    middle = k // 2 - 1
    for q in (0, 0.5, 1 - 1/k, 1, 1 + 1/k, 2, -k):
        anchor = middle if q <= 0 else 0
        relative = probabilities([
            (1-q)*(n-log_counts[anchor]) + q*(log(m)-log(masses[anchor]))
            for n, m in zip(log_counts, masses)
        ])
        assert total_variation(relative, tilted(q)) < 1e-10

    # Use the excess law for the continuous central contribution.
    q = 0.5
    probabilities_q = [exp(n + q*z) for n, z in zip(log_counts, logs)]
    excess = [b - a for a, b in zip(probabilities_i, probabilities_q)]
    excess_total = fsum(excess)
    excess_law = [value / excess_total for value in excess]
    gaussian = probabilities([-2*(1-q)*(i-k/2)**2/k for i in indices])
    gaussian_tv = total_variation(excess_law, gaussian)
    q = 1 - 0.75*k
    discrete = probabilities([-1.5*(i-k/2)**2 for i in indices])
    theta_tv = total_variation(tilted(q), discrete)

    # J is the smaller side. Count the middle exactly once if k is even.
    tilted_high = tilted(1 + 1/log(k))
    folded = [0.0] * (k//2)
    for i, value in zip(indices, tilted_high):
        folded[min(i, k-i) - 1] += value
    normalizer = -log(1-exp(-1))
    series = [exp(-i)/(i*normalizer) for i in range(1, len(folded) + 1)]
    series_tv = total_variation(folded, series) + (1 - fsum(series))/2

    print(f"{k:3d} {h:12.8f} {shannon:12.6f} {hierarchy:10.6f}"
          f" {gaussian_tv:11.7f} {theta_tv:11.7f} {series_tv:11.7f}")


def check_finite_cutoff():
    """Enclose every event at k=4, q=2 with rational endpoints."""
    lo, hi = Fraction(2645751, 10**6), Fraction(2645752, 10**6)
    assert lo**2 < 7 < hi**2
    p_min = (lo-2)/(2*(1+lo))
    p_max = (hi-2)/(2*(1+hi))
    r_min = (3-hi)/(2*(1+hi))
    r_max = (3-lo)/(2*(1+lo))
    z_min = 8*p_min**2+6*r_min**2
    z_max = 8*p_max**2+6*r_max**2
    assert p_min**2/z_max > Fraction(1, 10)

    # Integrate (1/P - p_i/Z)_+ against the selected atom masses.
    distances = {}
    cases = 0
    for i in range(9):
        for j in range(7):
            if i+j == 0:
                continue
            mass_min, mass_max = i*p_min+j*r_min, i*p_max+j*r_max
            low = i*p_min * max(0, 1/mass_max-p_max/z_min)
            low += j*r_min * max(0, 1/mass_max-r_max/z_min)
            high = i*p_max * max(0, 1/mass_min-p_min/z_max)
            high += j*r_max * max(0, 1/mass_min-r_min/z_max)
            distances[i, j] = low, high
            cases += comb(8, i)*comb(6, j)
    assert cases == 2**14-1
    best_upper = distances[8, 3][1]
    assert all(low > best_upper for key, (low, high) in distances.items()
               if key != (8, 3))
    for j, lower, upper in ((3, 920, 922), (4, 924, 926), (6, 1073, 1075)):
        low, high = distances[8, j]
        assert Fraction(lower, 10**4) < low <= high < Fraction(upper, 10**4)

    # At P0=Z/p, compare the relaxed optimum to the best whole event.
    relaxed_upper = (z_max/p_min-8*p_min)*(p_max-r_min)/z_min
    assert relaxed_upper < Fraction(84, 1000) < distances[8, 3][0]
    print(f"Exact rational bounds for {cases} whole events at k=4, q=2.")
    print("Optimum takes 8 outer strings and 3 central strings, TV in (0.0920,0.0922).")
    print("Every other count pair has higher TV. Relaxed optimum below 0.084.")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_log_moments()
    check_positive_basis()
    check_finite_cutoff()
    rows = certified_rows()
    print("Floating point diagnostics for finite k, without error certification.")
    print("hierarchy = 2k times the collision beyond the first pair / first pair.")
    print("TV columns: excess at q=1/2, tilt at q=1-3k/4, smaller side at q=1+1/log k.")
    print("  k          h_k      Shannon  hierarchy Gaussian-TV    theta-TV   series-TV")
    for k, (h, weights) in rows.items():
        compare(k, h, weights)


if __name__ == "__main__":
    main()
