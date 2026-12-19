"""Independent numerical checks of the transition formulas for paper 165.

The quadrature uses secant slopes of the original minimum on a uniform
partition.  Jensen gives a lower estimate of the integral.  Concavity
makes consecutive slopes decrease, so endpoint slopes of adjacent
intervals give an explicit upper bound on the same mesh.  These
floating-point checks complement the proof in the supplement.
"""
from math import e, exp, expm1, fsum, log


def root(f, left, right):
    """Bisect a simple root with a known sign change."""
    fleft = f(left)
    assert fleft * f(right) < 0
    for _ in range(72):
        mid = (left + right) / 2
        value = f(mid)
        if value == 0:
            return mid
        if value * fleft > 0:
            left = mid
        else:
            right = mid
    return (left + right) / 2


def p(v):
    return v * exp(-v)


def s(v):
    return v / expm1(v)


alpha = root(lambda v: p(v) - p(1 - s(v)), 1.0, 2.0)
beta = alpha + s(alpha)


def optimum(height):
    if height <= alpha:
        h = 1 - s(height)
        return h, exp(-h) / s(height)
    if height < beta:
        h = root(lambda v: p(v) - p(height), 0.0, 1.0)
        return h, 1 + exp(-h) - exp(-height)
    h = s(alpha)
    return h, 1 + (height - beta) / e + (1 - exp(-alpha)) * exp(-h)


def secants(height, h, n):
    """Return the integral for the polygonal interpolation on n equal cells."""
    last = 0.0
    values = []
    for i in range(1, n + 1):
        x = i / n
        y = min((height - h) * x, -x * log(x), h * (1 - x))
        values.append(exp(n * (y - last)))
        last = y
    return fsum(values) / n


def exact_on_arcs(height, h):
    """Integrate the minimum directly between all pairwise intersections."""
    a = height - h
    cuts = {0.0, 1.0, exp(-a), h / height}
    if 0 < h < 1:
        def difference(x):
            if x == 0:
                return -h
            if x == 1:
                return 1 - h
            return -x * log(x) / (1 - x) - h

        cuts.add(root(difference, 0.0, 1.0))
    pieces = []
    for left, right in zip(sorted(cuts), sorted(cuts)[1:]):
        mid = (left + right) / 2
        index = min(enumerate((a * mid, -mid * log(mid), h * (1 - mid))),
                    key=lambda pair: pair[1])[0]
        if index == 1:
            pieces.append(log(right / left) / e)
        else:
            pieces.append((right - left) * exp(a if index == 0 else -h))
    return fsum(pieces)


def check():
    print(f"alpha = {alpha:.14f}, beta = {beta:.14f}")
    assert 1.5707532231287 < alpha < 1.5707532231288
    assert 1.9829951923844 < beta < 1.9829951923845
    heights = [0.01, 0.5, 1, 1.3, alpha - 1e-6, alpha, alpha + 1e-6, 1.8,
               beta - 1e-6, beta, beta + 1e-6, 2, 2.7, 4, 7, 10]
    count = 0
    for height in heights:
        h, value = optimum(height)
        assert abs(exact_on_arcs(height, h) - value) < 2e-11
        n = 8192
        lower = secants(height, h, n)
        upper = lower + (exp(height - h) - exp(-h)) / n
        assert lower - 2e-11 <= value <= upper + 2e-11
        grid = 2500
        for j in range(grid + 1):
            observed = exact_on_arcs(height, height * (j / grid))
            assert observed <= value + 2e-11
            count += 1
        print(f"H = {height:.10f}  h = {h:.10f}  V = {value:.10f}")
    print(f"Integral and maximum checks passed on {count} grid points.")

    for height in [1.2, alpha, 1.8, beta, 3]:
        h, value = optimum(height)
        direction = 1 if height >= beta else -1
        losses = [value - exact_on_arcs(height, h + direction * eps)
                  for eps in (1e-3, 5e-4)]
        expected_ratio = 2 if alpha < height < beta else 4
        assert abs(losses[0] / losses[1] - expected_ratio) < 0.05
    print("One-sided losses at the optimal parameter have the predicted orders.")


if __name__ == "__main__":
    check()
