"""Numerical checks for the two stability estimates.

Uses direct mass iteration, positive logarithmic increments, and a
separate high-precision calculation with atom multiplicities.
Only the Python standard library is required. Assertions must be active.
Samples are independent diagnostics.
"""

from decimal import Decimal as D, localcontext
from functools import lru_cache
from math import expm1, fsum, log1p
from random import Random


def log_loss(t):
    """Evaluate t - log(1+t) with its small argument series."""
    if t >= 0.002:
        return t - log1p(t)
    return t * t * (0.5 - t * (1 / 3 - t * (1 / 4 - t * (1 / 5 - t / 6))))


def correction(masses, diffuse):
    """Stable A and B via successive insertion of single atoms."""
    a = masses[0]
    d = diffuse / a
    union = -expm1(-d)
    w = d - union
    if d < 0.001:
        w = d * d * (0.5 - d * (1 / 6 - d * (1 / 24 - d / 120)))
    b = diffuse
    e = diffuse * diffuse / 2
    for mass in masses[1:]:
        ratio = mass / a
        w += ratio * union
        union += ratio * (1 - union)
        e += mass * b
        b += mass
    A = a * w / 2
    B = e / 3 + A * (b - a + 2 * A) / 6
    return A, B


def orbit(masses, diffuse, max_steps=10000):
    """Compute an interval estimate by stopping with a second-order bracket."""
    head = []
    initial = correction(masses, diffuse)[0]
    for step in range(max_steps + 1):
        r = fsum(masses) + diffuse
        lam = max(0.0, 1 - r) + masses[0]
        if step % 16 == 0 or step == max_steps:
            A, B = correction(masses, diffuse)
            lo = A + B
            hi = 2 * A / lam
            if r < 0.4:
                hi = min(hi, lo / (1 - 6 * r * r))
            if step == max_steps or hi - lo <= initial * 1e-11:
                total = fsum(head)
                return (total + lo) / initial, (total + hi) / initial

        # The running sum groups log(1+x) factors by pairing each
        # added mass with the previous total. No tiny subtraction.
        running = diffuse
        value = log_loss(diffuse / lam)
        for mass in masses[1:]:
            value += log1p(mass * running / (lam * (lam + running + mass)))
            running += mass
        head.append(value)
        delta = max(0.0, 1 - r)
        masses = [x * (delta + x) for x in masses]
        diffuse *= delta
    raise AssertionError("missing terminal estimate")


@lru_cache(maxsize=None)
def scalar(r, index):
    x = r
    weight = 1.0
    terms = []
    for _ in range(25000):
        if index == 0:
            terms.append(weight * x / (1 - x / 2))
            weight *= 1 - x
            x *= 1 - x / 2
        elif index == 1:
            terms.append(weight * (6 / x) * log1p(x * x / (9 - 6 * x)))
            weight *= 1 - 2 * x / 3
            x *= 1 - 2 * x / 3
        else:
            terms.append(2 * log_loss(x / (1 - x)) / r)
            x *= 1 - x
    if index == 2:
        return fsum(terms) + x * (1 + 2 * x / 3) / r
    return fsum(terms) + weight * (1 + x / 3)


def sample_shapes():
    shapes = [
        ([1, 1, 1], 0),
        ([1], 1),
        ([1], 1e-4),
        ([1], 1000),
        ([1, 1], 0.01),
        ([1, 1, 0.5], 0),
        ([1, 0.5, 0.5], 0),
        ([1, 0.999, 0.999], 0),
        ([1, 1, 1, 0.01], 0),
        ([1] * 5, 0),
        ([1, 0.5], 1e-5),
        ([1, 0.0001, 0.0001], 0),
    ]
    for x in (0.01, 0.001, 0.0001):
        shapes.extend([
            ([1, 1, x], 0),
            ([1, 1 - x, x * x], 0),
            ([1, 1, 1 - x], 0),
            ([1, 1 - x, 1 - 2 * x], 0),
        ])
    rng = Random(211191)
    for _ in range(10):
        ratios = [1] + sorted([rng.random() ** 3 for _ in range(4)], reverse=True)
        shapes.append((ratios, rng.random() ** 2))
    return shapes


def both_ends():
    lower = []
    upper = []
    ranges = (0.05, 0.2, 0.353398, 0.3534, 0.6, 0.98, 0.999999, 1.0)
    ambiguous = 0
    for r in ranges:
        m0, m1 = scalar(r, 0), scalar(r, 1)
        m = min(m0, m1)
        for ratios, d in sample_shapes():
            total = fsum(ratios) + d
            masses = [r * t / total for t in ratios]
            lo, hi = orbit(masses, r * d / total)
            assert hi + 1e-10 >= m and lo <= hi + 1e-10
            a, a2, a3 = (masses + [0, 0])[:3]
            lam = (1 - r) + a
            x2, x3 = (a - a2) / r, (a - a3) / r
            q2 = (fsum(ratios[2:]) + d) / total
            q3 = (fsum(ratios[3:]) + d) / total
            cost = r / lam * (q3 + (1 - r) * x2 * x3)
            cost += min(
                m0 - m + r * (r - a) * q2 / lam,
                m1 - m + r * abs(r - 3 * a) / lam,
            )
            if cost < 1e-14:
                assert abs((lo + hi) / 2 - m) < 1e-7
            elif lo - m <= max(2e-11, hi - lo):
                ambiguous += 1
            else:
                lower.append(((lo + hi) / 2 - m) / cost)
            if r < 1:
                g = scalar(r, 2)
                scale = (1 - r) * lam / a
                assert (g - hi) * scale >= 1 / 96 - 1e-7
                assert (g - lo) * scale <= 28 + 1e-7
                upper.append((g - (lo + hi) / 2) * scale)
    print(f"{len(sample_shapes()) * len(ranges)} finite-orbit checks passed.")
    print("Resolved lower cost ratios", len(lower), min(lower), max(lower))
    print("Unresolved within the tail tolerance", ambiguous)
    print("Scaled upper deficits", len(upper), min(upper), max(upper))


def transition():
    """The first step uses exact atom multiplicities, then analytic brackets."""
    maximum = D(0)
    samples = 0
    moment_worst = D(0)
    moment_samples = 0
    transfer_worst = D(0)
    for power in (4, 8, 16, 24):
        delta = D(10) ** (-power)
        r = 1 - delta
        t = r * delta
        front = 2 / delta + 2 * delta.ln() / r
        Glo = front + delta * (1 + 2 * t / 3)
        Ghi = front + delta * (1 + (1 / (1 - t) ** 2 - 1) / 3)
        for a in (delta ** 3, delta ** 2, delta, 9 * delta, delta.sqrt(), D(".4")):
            b = r - a
            lam = delta + a
            h = a / lam
            for shape in (D(".125"), D(".75"), D(1)):
                mass = shape * a
                for part in (D(0), D(".25"), D(1)):
                    count = (b * part) // mass
                    rem = b - count * mass
                    H = D(0)
                    if shape < 1 or count == 0:
                        logH = -rem / a
                        if count:
                            logH += count * (1 - shape).ln()
                        if logH > -400:
                            H = logH.exp()
                    A = (b - a + a * H) / 2
                    mean = count * mass * shape / b
                    energy = (b * b - count * mass ** 2) / 2
                    B = energy / 3 + A * (b - a + 2 * A) / 6
                    transfer = (2 * r / 3 - B / A) / a
                    predicted_transfer = 1 - H / 6 - b * (1 - mean - H) / (6 * A)
                    # The direct subtraction loses up to 72 decimal places.
                    assert abs(transfer - predicted_transfer) < D("1e-90")
                    assert D(1) / 6 < transfer <= 1 + D("1e-90")
                    current = lam.ln() + rem / lam + count * (1 + mass / lam).ln()
                    a1 = a * lam
                    mass1 = mass * (delta + mass)
                    b1 = rem * delta + count * mass1
                    r1 = a1 + b1
                    e1 = (b1 * b1 - count * mass1 ** 2) / 2
                    H1 = D(0)
                    if mass1 < a1 or count == 0:
                        logH1 = -rem * delta / a1
                        if count:
                            logH1 += count * (1 - mass1 / a1).ln()
                        if logH1 > -400:
                            H1 = logH1.exp()
                    A1 = (b1 - a1 + a1 * H1) / 2
                    B1 = e1 / 3 + A1 * (b1 - a1 + 2 * A1) / 6
                    tail_min = A1 + B1
                    tail_max = 2 * A1 / (1 - b1)
                    if 6 * r1 * r1 < 1:
                        tail_max = min(tail_max, tail_min / (1 - 6 * r1 * r1))
                    assert tail_min <= tail_max + D("1e-130")
                    lo = delta / h * (Glo - (current + tail_max) / A)
                    hi = delta / h * (Ghi - (current + tail_min) / A)
                    assert lo > D(1) / 96 and hi < 28
                    f = (1 - (1 + h * shape).ln() / (h * shape)) / h
                    prediction = 2 + 2 * (1 - h) * count * mass / b * f
                    prediction += 2 * delta / h * (1 - h).ln()
                    error = max(abs(lo - prediction), abs(hi - prediction)) / delta
                    maximum = max(maximum, error)
                    samples += 1
                    # For much smaller h the independent tail intervals
                    # above are wider than the next term under test.
                    if lam <= D(".125") and h >= lam / 2:
                        average = count * mass * f / b
                        refined = 2 + 2 * (1 - h) * average
                        refined -= 2 * delta * (1 - h * average) / (b - a)
                        refined += 2 * delta * (1 - h).ln() / (r * h)
                        refined -= 4 * delta * lam * lam.ln() / (r * (b - a))
                        for value in (lo, hi):
                            residual = (refined - value) / (delta * lam) - mean
                            moment_worst = max(moment_worst, abs(residual) / lam)
                            third = value - delta * lam * transfer
                            residual_star = (refined - third) / (delta * lam) - (2 + 4 * mean) / 3
                            transfer_worst = max(transfer_worst, abs(residual_star) / lam)
                        moment_samples += 1
    assert maximum < 100
    print(f"{samples} endpoint-profile checks passed with max error/delta {maximum:.7f}.")
    assert transfer_worst < 100
    print(f"{samples} transfer identities and {moment_samples} refined transfer checks passed.")
    print(f"Maximum refined third-order error/lambda {transfer_worst:.7f}.")
    assert moment_worst < 100
    print(f"{moment_samples} next-scale checks passed with max error/lambda {moment_worst:.7f}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    with localcontext() as context:
        context.prec = 170
        transition()
    both_ends()
