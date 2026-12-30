"""Check the two upper witnesses for p=179, e=6 with exact arithmetic.

Each extension-field element is represented by its real and imaginary
parts since -1 is not a square modulo 179. Coefficients start at degree 0.
This checks witnesses. The exclusion of smaller orders is in the paper.
"""

from collections import Counter
from math import comb

P = 179
ZERO, ONE = (0, 0), (1, 0)
THETA = (0, 1)


def plus(x, y):
    return (x[0] + y[0]) % P, (x[1] + y[1]) % P


def times(x, y):
    return (x[0] * y[0] - x[1] * y[1]) % P, (x[1] * y[0] + x[0] * y[1]) % P


def power(x, n):
    result = ONE
    while n:
        if n & 1:
            result = times(result, x)
        x = times(x, x)
        n //= 2
    return result


def conjugate(x):
    return x[0], -x[1] % P


def divide(x, y):
    assert y != ZERO
    return times(x, power(y, P * P - 2))


def trace(x):
    return (2 * x[0] % P, 0)


def polynomial(scale, poly):
    return [times(scale, x) for x in poly]


def product(a, b):
    c = [ZERO] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] = plus(c[i + j], times(x, y))
    return c


def evaluate(poly, t):
    a = ZERO
    for x in reversed(poly):
        a = plus(times(a, (t, 0)), x)
    return a


def word(poly):
    assert len(poly) <= 7 and all(y == 0 for _, y in poly)
    return tuple(x for x, _ in poly) + (0,) * (7 - len(poly))


def check_rank(perms, shift):
    """One homogeneous system, after setting the first polynomial to zero.

    Stop at the rank upper bound from the displayed nonconstant solution,
    which is checked at every column before calling this function.
    """
    order = len(perms[0])
    width = 7 * (order - 1)
    pivots = {}
    for t, perm in enumerate(perms):
        col = [pow(t, d, P) for d in range(7)]
        for i, u in enumerate(perm):
            j = (u + shift) % order
            if i == j:
                continue
            row = [0] * width
            if i:
                row[7 * (i - 1) : 7 * i] = col
            if j:
                row[7 * (j - 1) : 7 * j] = [(-x) % P for x in col]
            for k, value in enumerate(row):
                if not value:
                    continue
                if k not in pivots:
                    inverse = pow(value, -1, P)
                    pivots[k] = [(inverse * x) % P for x in row[k:]]
                    break
                row[k:] = [(x - value * y) % P for x, y in zip(row[k:], pivots[k])]
            if len(pivots) == width - 1:
                return len(pivots)
    return len(pivots)


def verify(order, rho, alpha=None, beta=None):
    degree = (P + 1) // order
    tau = divide(conjugate(rho), rho)
    labels = [power(tau, i) for i in range(order)]
    index = {z: i for i, z in enumerate(labels)}
    assert len(index) == order and power(tau, order) == ONE
    U = [
        times((comb(degree, i), 0), power(THETA, degree - i)) for i in range(degree + 1)
    ]
    W = [conjugate(x) for x in U]
    if order == 36:
        H, G = [ZERO, ONE], [ONE]
    else:
        assert order == 60 and divide(alpha, beta) == rho
        H = [trace(x) for x in polynomial(alpha, U)]
        G = [trace(x) for x in polynomial(beta, U)]
    x, y = [], []
    for z in labels:
        x.append(word(product(H, [trace(c) for c in polynomial(z, U)])))
        y.append(word(product(G, [trace(c) for c in polynomial(times(rho, z), U)])))
    assert len(set(x)) == len(set(y)) == order
    perms = []
    h_roots, g_roots = [], []
    for t in range(P):
        if evaluate(H, t) == ZERO:
            h_roots.append(t)
            perm = [(i - 1) % order for i in range(order)]
        elif evaluate(G, t) == ZERO:
            g_roots.append(t)
            perm = list(range(order))
        else:
            ratio = divide(evaluate(W, t), evaluate(U, t))
            perm = [index[divide(ratio, z)] for z in labels]
        assert sorted(perm) == list(range(order))
        perms.append(perm)
        xv, yv = (
            [sum(v * pow(t, j, P) for j, v in enumerate(row)) % P for row in axis]
            for axis in (x, y)
        )
        for i, j in enumerate(perm):
            assert xv[i] == xv[j] and yv[i] == yv[(j + 1) % order]
    delta = (
        sum(
            (x[i][1] + y[i][1]) ** 2 - (x[i][1] + y[(i + 1) % order][1]) ** 2
            for i in range(order)
        )
        % P
    )
    print(
        "order",
        order,
        "tau",
        tau,
        "roots",
        h_roots,
        g_roots,
        "matched columns",
        len(perms),
        "quadratic discrepancy",
        delta,
        flush=True,
    )
    assert delta
    if order == 36:
        assert tau == (138, 162) and delta == 104
        return

    assert sorted([h_roots, g_roots]) == [[4, 37, 88], [41, 51, 129]]
    line = (1, 0, 3, 0, 3, 0, 1)
    total = Counter()
    for ratio in range(1, P):
        count = Counter()
        for i in range(order):
            for sign, j in [(1, i), (-1, (i + 1) % order)]:
                v = [(a + ratio * b) % P for a, b in zip(x[i], y[j])]
                coset = tuple((a - v[-1] * b) % P for a, b in zip(v, line))
                count[coset] += sign
        total.update(u for u in count.values() if u)
    assert total == {1: 10620, -1: 10680, 60: 1}
    real = sum(([1, 0, -1, 0][u % 4] - 1) * n for u, n in total.items())
    imag = sum([0, 1, 0, -1][u % 4] * n for u, n in total.items())
    assert (real, imag) == (-21300, -60)
    print(
        "nonzero hit differences",
        sorted(total.items()),
        "increments",
        real,
        imag,
        flush=True,
    )
    ranks = [check_rank(perms, shift) for shift in (0, 1)]
    assert ranks == [412, 412]
    print("axis ranks after removing translations", ranks, "of", 7 * (order - 1))


if __name__ == "__main__":
    verify(36, (1, 13))
    beta = (1, 14)
    verify(60, beta, times(beta, beta), beta)
