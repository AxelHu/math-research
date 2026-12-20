"""Rational certificates for separated indicators, without an LP solver."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product


def require(condition, why):
    if not condition:
        raise ArithmeticError(why)


def suffix(n, i):
    return tuple(range(i, n))


def optimal_assignments(heights, atoms, q=2):
    """Compute exact costs of every priority order at this integer q."""
    records = {}
    for order in permutations(range(len(heights))):
        loads = [Q(0)] * len(heights)
        for active, mass in atoms.items():
            i = next(j for j in order if j in active)
            loads[i] += mass
        cost = sum(h**(q-1) * m**q for h, m in zip(heights, loads))
        records[tuple(loads)] = cost
    best = max(records.values())
    return best, {key for key in records if records[key] == best}


def check_general_blocks():
    trials = 0
    separated = 0
    for n in (2, 3, 4):
        for q in (2, 3, 4, 5):
            for u in (Q(1, 10), Q(1, 5), Q(1, 3), Q(3, 5)):
                h = [u**i for i in range(n)]
                x = [h0**(q-1) for h0 in h]
                for m in product((1, 2, 5), repeat=n):
                    price = [x[i]*m[i]**q for i in range(n)]
                    tests = [
                        x[i+1]*(m[i]+m[i+1])**q <= price[i]+price[i+1]
                        for i in range(n-1)
                    ]
                    atoms = {suffix(n, i): m[i] for i in range(n)}
                    best, _ = optimal_assignments(h, atoms, q)
                    require((sum(price) == best) == all(tests), "adjacent criterion")
                    trials += 1
                    separated += all(tests)
    print("integer orders 2,3,4,5:", trials, "tests,", separated, "natural optima")


def geometric(n, b):
    """All adjacent constraints are active. h_i=4^-i and B_i=b^i."""
    w, tau = Q(1, 2), Q(3, 4)
    require(b > tau and w*b < 1, "invalid geometric input")
    x = [w**i for i in range(n)]
    h = [x0**2 for x0 in x]
    B = [b**i for i in range(n)]
    tails = [(x[i]*B[i])**2 for i in range(n)] + [Q(0)]
    a = [tails[i]-tails[i+1] for i in range(n)]   # a_i=lambda_i*h_i
    normalizer = sum(a[i]/x[i]**2 for i in range(n))
    sigma = [tau**i for i in range(n)]
    d = sum(u*v for u, v in zip(B, sigma)) / sum(v*v for v in sigma)
    y = [d*v for v in sigma]
    m = [u/v for u, v in zip(y, x)]
    atoms = {suffix(n, i): m[i] for i in range(n)}
    P = sum(v*v for v in y)
    U = sum(v*v for v in B)
    alpha = Q(0)
    theta = []
    Z = []
    for i in range(n-1):
        alpha = (alpha+y[i]-B[i])/tau
        z = w*y[i]+y[i+1]
        Z.append(z)
        theta.append(alpha/(z-y[i+1]))
    require(B[-1] == y[-1]+alpha, "terminal multiplier")
    require(all(t >= 0 for t in theta), "negative multiplier")
    require(sum(c*v for c, v in zip(B, y)) == P < U, "pool value")
    D, tight = optimal_assignments(h, atoms)
    require(D == P, "projected cost")
    print(f"n={n}, b={b}, normalization={normalizer}, P={P}, U={U}")
    print(" V", *y, "theta", *theta)
    shifts = {}
    for mask in product((0, 1), repeat=n-1):
        if any(a0*b0 for a0, b0 in zip(mask, mask[1:])):
            continue
        loads = m.copy()
        for i, present in enumerate(mask):
            if present:
                loads[i+1] += loads[i]
                loads[i] = Q(0)
        shifts[mask] = tuple(loads)
    require(set(shifts.values()) == tight, "tight order classification")
    if b == 1 and n == 3:
        require(theta == [Q(1, 2), Q(2, 3)], "overlap failure")
        dy = [Q(0)]
        for i in range(2):
            dy.append(tau*dy[-1] + 1/(Z[i]-y[i+1]))
        eps = Q(1, 1000)
        perturbed = {suffix(n, i): (y[i]+eps*dy[i])/x[i] for i in range(n)}
        D2, _ = optimal_assignments(h, perturbed)
        L2 = sum(B[i]*(y[i]+eps*dy[i]) for i in range(n))
        require(L2**2 > P*D2, "overlap counterexample")
        print(" incompatible marginals, improved ratio", L2**2/D2)
        return
    require(n <= 3 and sum(theta) <= 1, "expected unique distribution")
    pi = {
        mask: (theta[mask.index(1)] if any(mask) else 1-sum(theta))
        for mask in shifts
    }
    active_failures = []
    for k in range(1, n+1):
        for active in combinations(range(n), k):
            v = sum(pi[mask] * max(x[j]**2*loads[j] for j in active)
                    for mask, loads in shifts.items())
            rhs = sum(a[i] for i in active)
            if active == suffix(n, min(active)):
                require(v**2 == rhs, "missing suffix equality")
            elif v**2 <= rhs:
                active_failures.append((active, v, rhs))
    if n == 2 and b == Q(6, 5):
        require(active_failures == [((0,), Q(16, 25), Q(16, 25))],
                "singleton obstruction")
        eps = Q(1, 1000)
        adjusted = atoms.copy()
        adjusted[(0,)] = eps
        adjusted[(1,)] += 4*eps
        D2, _ = optimal_assignments(h, adjusted)
        L2 = P + eps*(Q(4, 5) + 4*x[1]*B[1])
        require(L2**2 > P*D2, "singleton counterexample")
        print(" missing singleton, improved ratio", L2**2/D2)
        return
    require(not active_failures, "unexpected support failure")
    simple = []
    for i in range(n-1):
        lower = x[i]*(B[i]-theta[i]*w*Z[i])
        simple.append(lower >= 0 and lower**2 >= tails[i]-a[i+1])
    print(" exact global value", P/normalizer, "simple tests", *simple)
    if n == 3 and b == Q(4, 5):
        require(simple == [False, True], "full criterion needed")


def main():
    check_general_blocks()
    geometric(3, Q(19, 25))
    geometric(3, Q(4, 5))
    geometric(3, Q(1))
    geometric(2, Q(6, 5))
    print("PASS")


if __name__ == "__main__":
    main()
