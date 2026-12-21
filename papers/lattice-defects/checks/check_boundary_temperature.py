#!/usr/bin/env python3
"""Exact finite tests for two boundary regimes. No asymptotic inference.

The first verifier computes certified intervals for the probability of
central symbol 0 with exp(-t) = 1 / denominator. It does not assume that
observed concentration persists as the size grows. The second verifier
fixes the two complete binary words and checks the ternary subdivision.
"""

from fractions import Fraction
from math import isqrt


def require(test, details):
    if not test:
        raise ValueError(details)


def floor_log3(n):
    exponent = 0
    while 3**(exponent+1) <= n:
        exponent += 1
    return exponent


def word_weight(x, w, n):
    value = 1
    for _ in range(n):
        x, digit = divmod(x, 3)
        value *= w[digit]
    require(x == 0, "word overflow")
    return value


def prefix_factory(w, n):
    """Unnormalized mass of all N-trit integers strictly below end."""
    tail = [sum(w)**a for a in range(n+1)]
    offsets = (0, w[0], w[0]+w[1])
    powers = [3**a for a in range(n+1)]

    def prefix(end):
        require(0 <= end <= powers[n], end)
        if end == powers[n]:
            return tail[n]
        result = 0
        product = 1
        for a in range(n-1, -1, -1):
            if not end:
                break
            digit, end = divmod(end, powers[a])
            result += product*offsets[digit]*tail[a]
            product *= w[digit]
        return result

    return prefix


def sparse_inputs(n, cutoff):
    """Generate each X with 2 #zeros + #twos at most cutoff exactly once."""
    powers = [3**i for i in range(n)]

    def visit(x, start, cost):
        yield x, cost
        if cost < cutoff:
            for i in range(start, n):
                yield from visit(x+powers[i], i+1, cost+1)
                if cost+2 <= cutoff:
                    yield from visit(x-powers[i], i+1, cost+2)

    yield from visit((3**n-1)//2, 0, 0)


def enclosure(n, denominator, cutoff):
    d = denominator
    K, L = 2**n, 3**n
    unit = 6**(n-n//2-1)
    prefix = prefix_factory((d*d, 1, d), n)
    total = (d*d+d+1)**n
    mass_x = 0
    counted = 0
    bins = [0]*6
    scales = [d**(2*n-cost) for cost in range(cutoff+1)]
    for x, cost in sparse_inputs(n, cutoff):
        counted += 1
        weight = scales[cost]
        mass_x += weight
        s, end = K*x, K*(x+1)
        while s < end:
            y = s % L
            next_s = min(end, s+L-y, (s//unit+1)*unit)
            label = (s//unit) % 6
            bins[label] += weight*(prefix(y+next_s-s)-prefix(y))
            s = next_s
    # The interval for Y has length K and is in a cyclic ternary grid.
    # It intersects at most two aligned blocks of length 3**a >= K.
    a = floor_log3(K-1)+1
    upper_y = min(total, 2*(d*d)**(n-a)*(d*d+d+1)**a)
    remainder = (total-mass_x)*upper_y
    require(remainder >= 0, "negative tail")
    return bins, remainder, counted


def downward(x):
    return f"{x.numerator*1000000//x.denominator/1000000:.6f}"


def upward(x):
    return f"{-((-x.numerator*1000000)//x.denominator)/1000000:.6f}"


def report(n, d, cutoff):
    b, rest, counted = enclosure(n, d, cutoff)
    total = sum(b)
    scale = d**(4*n)
    lo, hi = Fraction(total, scale), Fraction(total+rest, scale)
    p, q = Fraction(b[0], total+rest), Fraction(b[0]+rest, total+rest)
    print(f"N={n:2d} d={d:3d} cutoff={cutoff} inputs={counted:6d} "
          f"scaled Z in [{downward(lo)},{upward(hi)}] "
          f"P(0) in [{downward(p)},{upward(q)}]")


def check_small():
    for n in range(1, 6):
        d, K, L = n+2, 2**n, 3**n
        unit = 6**(n-n//2-1)
        exact = [0]*6
        for s in range(K*L):
            x, y = s//K, s % L
            exact[(s//unit) % 6] += (
                word_weight(x, (1, d*d, d), n)*word_weight(y, (d*d, 1, d), n))
        full, tail, count = enclosure(n, d, 2*n)
        require((full, tail, count) == (exact, 0, L), ("exact", n))
        for cutoff in range(2*n+1):
            lower, rem, _ = enclosure(n, d, cutoff)
            require(all(x <= y for x, y in zip(lower, exact)), ("lower", n))
            require(sum(exact)-sum(lower) <= rem, ("tail", n))
    print("PASS all 6**N configurations through N=5, all tail cutoffs")


def subdivision(n, q, v):
    K, L = 2**n, 3**n
    start = (q*L-v+K-1)//K
    end = ((q+1)*L-v+K-1)//K
    h = floor_log3(K)
    largest = n-h
    lowest = max(0, largest-isqrt(n)-1)
    size = 3**largest
    blocks = list(range((start//size)*size, end, size))
    kept = []
    for b in range(largest, lowest-1, -1):
        crossing = []
        for x in blocks:
            y0 = (K*x+v-q*L) // 3**(h+b+3)
            y1 = (K*(x+size-1)+v-q*L) // 3**(h+b+3)
            if start <= x and x+size <= end and y0 == y1:
                kept.append((x, size))
            else:
                crossing.append(x)
        require(len(crossing) <= 2+2*(largest-b), ("crossings", n, b))
        if b == lowest:
            break
        size //= 3
        blocks = [x+i*size for x in crossing for i in range(3)
                  if x+i*size < end and x+(i+1)*size > start]
    portions = kept + [(max(x, start), min(x+size, end)-max(x, start)) for x in crossing]
    cursor = start
    for x, length in sorted(portions):
        require(x == cursor and length > 0, ("partition", n))
        cursor += length
    require(cursor == end, ("partition end", n))
    # The exponent at each trit is either 0 or log(1+1/d).
    d = isqrt(n)+1
    scales = [(d+1)**e*d**(2*n-e) for e in range(2*n+1)]
    bins = [0]*6
    for x in range(start, end):
        s = K*x+v
        t = x
        y = s % L
        exponent = 0
        for i in range(n):
            t, first = divmod(t, 3)
            y, second = divmod(y, 3)
            exponent += (first == i % 3) + (second == (1+i) % 3)
        bins[(s//6**(n-n//2-1)) % 6] += scales[exponent]
    distance = Fraction(sum(abs(6*m-sum(bins)) for m in bins), 12*sum(bins))
    print(f"mark N={n:2d} q={q} v={v} total={end-start} "
          f"kept={sum(length for _, length in kept)} "
          f"TV of one central digit <= {upward(distance)}")


def main():
    check_small()
    print("Critical d=N and three fixed-parameter comparisons")
    for args in [(6, 6, 12), (10, 10, 6), (16, 16, 5), (24, 24, 4),
                 (36, 36, 4), (64, 64, 3),
                 (6, 64, 12), (16, 64, 5), (36, 64, 4)]:
        report(*args)
    print("Ternary block subdivision and position-dependent fields")
    for n in [8, 14, 21, 28]:
        for q, v in [(0, 0), (2**n-1, 2**n-1), (2**n//3, 2**n//5)]:
            subdivision(n, q, v)
    print("PASS finite statements only")


if __name__ == "__main__":
    main()
