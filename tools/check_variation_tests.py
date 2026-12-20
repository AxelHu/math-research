#!/usr/bin/env python3
"""Finite identities for Preprint 244. No numerical estimate of the remainder."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd, isclose, log


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def scaled_pair(P, Q):
    """Remove the extremal common slopes in the prime valuations."""
    def factors(x):
        out = Counter()
        p = 2
        while p * p <= x:
            while x % p == 0:
                out[p] += 1
                x //= p
            p += 1
        if x > 1:
            out[x] += 1
        return out

    left, right = factors(P), factors(Q)
    slope = min(F(left[t], right[t]) for t in right)
    other = min(F(right[t], left[t]) for t in left)
    if slope * other == 1:
        return None
    p, a = divmod(P ** slope.denominator, Q ** slope.numerator)
    q, b = divmod(Q ** other.denominator, P ** other.numerator)
    require(a == b == 0 and min(p, q) >= 2, "adjustment")
    require(set(factors(p)) - set(factors(q)), "missing prime on left")
    require(set(factors(q)) - set(factors(p)), "missing prime on right")
    return p, q


def reverse_prices(q, n, observations):
    words = Counter()
    for w, x in observations:
        words[x] += w
    total = sum(words.values())
    direct = sum(w * log(w * q**n / total) for w in words.values() if w)
    chain = 0.0
    for t in range(n):
        place = q ** (n - t - 1)
        suffix, joint = Counter(), Counter()
        for w, x in observations:
            suffix[x % place] += w
            joint[x % place, (x // place) % q] += w
        for (s, digit), w in joint.items():
            if w:
                chain += w * log(q * w / suffix[s])
    require(isclose(chain, direct, abs_tol=1e-10), "conditional entropy chain")
    return direct


def branch_case(p, q, b, D, J):
    """Check a small translated grid using the discontinuous test {x}-1/2."""
    P0 = p**D
    n = 2 * J
    size = q**n
    samples = [(i % 5, (37*i*i + 11*i + 3) % size) for i in range(9)]
    samples += [(0, size-1), (1, 0), (2, 0), (1, size//2)]
    deficit = reverse_prices(q, n, samples)

    def saw(x):
        return x % 1 - F(1, 2)

    @lru_cache(None)
    def X(j, k, word):
        result = []
        for r in range(P0):
            y = q**j * (F(word, size) + F(r, P0))
            acc = 0
            for i in range(b):
                M = q**k // gcd(q**k, p**i)
                require(M >= 2**k, "reverse grid")
                acc += saw(M * p**i * y) / M
            result.append(acc / b)
        return tuple(result)

    # Read one digit followed by its suffix, with an arbitrary earlier prefix.
    # Averaging the possible digits must give exactly the next X.
    def increment(t, word):
        change = [F(0)] * P0
        place = q ** (n-1-t)
        for k in range(J):
            j = t-k
            if not 0 <= j < J:
                continue
            actual = X(j, k, word)
            values = [X(j, k, word % place + a*place) for a in range(q)]
            require(values[(word // place) % q] == actual, "prefix independence")
            mean = tuple(sum(row)/q for row in zip(*values))
            require(mean == X(j, k+1, word), "averaging one digit")
            for r in range(P0):
                change[r] += actual[r] - mean[r]
        return change

    moment = F(0)
    for w, word in samples:
        by_time = [increment(t, word) for t in range(n)]
        for r in range(P0):
            initial = sum(X(j, 0, word)[r] for j in range(J))
            residue = sum(X(j, J, word)[r] for j in range(J))
            require(sum(row[r] for row in by_time) == initial-residue, "telescope")
            moment += w * initial**2 / P0
    print(f"p={p} q={q} grid={P0} digits={n} KL={deficit:.8f} moment={moment}")


def check_primitives(atoms):
    """Exact piecewise linear pushforwards for a rational Haar/atomic mixture."""
    M = len(atoms)
    u = sum(atoms)
    require(0 <= u <= 1, "atomic mass")
    beta = 1-u
    center = sum((F(1, 2) - F(i, M)) * x for i, x in enumerate(atoms))
    forward, backward = [], []
    mass = F(0)
    for i, w in enumerate(atoms):
        x = F(i, M)
        # On the jump interval of the quantile, the target is x.
        low = mass - u*x - center
        mass += w
        high = mass - u*x - center
        if w:
            backward.append((low, high, w))
        end = high - u/M
        forward.append((high, end, F(1, M)))
        if beta:
            backward.append((high, end, beta/M))
    require(sum(w for _, _, w in backward) == 1, "quantile mass")
    require(sum((x+y)*w/2 for x, y, w in forward) == 0, "centered")
    require(all(abs(x) <= F(1, 2) and abs(y) <= F(1, 2)
                for x, y, _ in forward+backward), "displacement length")

    def moment(parts, p):
        def avg(x, y):
            if x == y:
                return abs(x)**p
            return (x*abs(x)**p - y*abs(y)**p) / ((p+1)*(x-y))
        return sum(avg(x, y)*w for x, y, w in parts)

    def hinge(parts, threshold):
        def avg(x, y):
            a, b = max(0, x-threshold), max(0, y-threshold)
            if x == y:
                return a
            return (a*a-b*b) / (2*(x-y))
        return sum(avg(x, y)*w for x, y, w in parts)

    for p in (1, 2, 3, 10):
        cost = moment(forward, p)
        require(cost == moment(backward, p), "absolute quantile moment")
        sharp = (u/2)**p / (p+1)
        require(cost <= sharp, "convex mixture bound")
        if sum(w > 0 for w in atoms) <= 1:
            require(cost == sharp, "one point and Haar")
    for j in range(-6, 7):
        v = F(j, 12)
        value = hinge(forward, v)
        require(value == hinge(backward, v), "hinge identity")
        require(value <= hinge([(-u/2, u/2, 1)], v), "hinge bound")


def main():
    pairs = shared = 0
    for P, Q in product(range(2, 81), repeat=2):
        res = scaled_pair(P, Q)
        if res is not None:
            pairs += 1
            shared += gcd(*res) > 1
    require(shared > 0, "noncoprime examples")
    print(f"independent pairs={pairs}, shared primes after adjustment={shared}")
    for params in [(2, 3, 2, 4, 3), (6, 10, 2, 2, 2), (10, 6, 2, 2, 2),
                   (12, 15, 2, 2, 2)]:
        branch_case(*params)
    cases = 0
    for weights in product(range(5), repeat=4):
        if sum(weights) <= 4:
            check_primitives([F(w, 4) for w in weights])
            cases += 1
    print(f"rational mixture checks={cases}, including pure atoms and Haar")
    print("PASS preprint 244")


if __name__ == "__main__":
    main()
