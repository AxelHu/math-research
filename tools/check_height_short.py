"""Verify all alternating programs with delays bounded by 1, 2 or 3.

Run without -O. Only the Python standard library is required.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd

# Entries of 24 times the interpolation matrices in local output order.
A, C = "1246", "0146"
MATRIX = {
    A: ((6, -8, 3, -1), (90, 120, -15, -3), (-270, 120, -27, -15)),
    C: ((-72, 18, 9, -3), (-360, 180, 30, -18), (-360, -180, 18, -30)),
}
OUTPUT = {A: "035", C: "235"}
MIRROR = "1024365"
SCALE = 24**3


def options(word, t, site):
    """List (delay, source coordinate), including the zero input."""
    yield 0, None
    for d in (1, 2, 3):
        r = (t - d) % 3
        j = MIRROR[int(site)] if d % 2 else site
        if j in OUTPUT[word[r]]:
            yield d, 3*r + OUTPUT[word[r]].index(j)


def transfer(word, slots):
    """Build the block transition scaled by 24^3.

    A delay of at most three stays in the block or reads the preceding
    block. Keep only coordinates read from the preceding block. All
    other columns vanish, so this restriction preserves det(I-uT).
    """
    past = sorted({src for i, (d, src) in enumerate(slots) if d > i // 4})
    rows = []
    for t, basis in enumerate(word):
        inputs = []
        for d, src in slots[4*t : 4*t+4]:
            v = [0] * len(past)
            if d > t:
                v[past.index(src)] = SCALE
            elif d:
                v = rows[src]
            inputs.append(v)
        columns = list(zip(*inputs))
        for a, b, c, e in MATRIX[basis]:
            row = []
            for x, y, z, w in columns:
                q, r = divmod(a*x + b*y + c*z + e*w, 24)
                assert r == 0
                row.append(q)
            rows.append(row)
    return [rows[i] for i in past]


def determinant(matrix):
    """Use Newton identities, undo the scaling and clear denominators."""
    n = len(matrix)
    traces = []
    coeff = [1]
    power = matrix
    for k in range(1, n+1):
        traces.append(sum(power[i][i] for i in range(n)))
        q, r = divmod(-sum(a*b for a, b in zip(coeff, reversed(traces))), k)
        assert r == 0
        coeff.append(q)
        if k < n:
            columns = list(zip(*power))
            power = [
                [sum(a*b for a, b in zip(row, col)) for col in columns]
                for row in matrix
            ]
    while not coeff[-1]:
        coeff.pop()
    coeff = [c * SCALE**(len(coeff)-1-k) for k, c in enumerate(coeff)]
    common = gcd(*coeff)
    coeff = tuple(c // common for c in coeff)
    assert coeff[0] & (coeff[0] - 1) == 0
    return coeff


def valuation(a):
    assert a
    return (a & -a).bit_length() - 1


@lru_cache(None)
def dyadic(q):
    """Round 2^q up to a multiple of 2^(-20) by integer comparisons."""
    a, b = q.numerator, q.denominator
    low, high = 0, 2**30
    x = 2 ** (a + 20*b)
    while high - low > 1:
        mid = (low + high) // 2
        if mid**b >= x:
            high = mid
        else:
            low = mid
    assert (high - 1)**b < x <= high**b
    return Fraction(high, 2**20)


def below(coeff, radius):
    """Check that the reversed determinant has all roots inside the radius."""
    if radius <= 1:
        return False
    a, b = radius.numerator, radius.denominator
    n = len(coeff) - 1
    p = [c * a**(n-k) * b**k for k, c in enumerate(coeff)]
    if abs(p[0]) > sum(map(abs, p[1:])):
        return True
    # Schur reduction of a real polynomial in descending powers.
    while len(p) > 1:
        if abs(p[-1]) >= abs(p[0]):
            return False
        p = [p[0]*x - p[-1]*y for x, y in zip(p, reversed(p))][:-1]
        common = gcd(*p)
        p = [x // common for x in p]
    return True


TOP = {
    2: ("001002102101", (256, 989, -165)),
    3: ("010130102131", (256, -1085, -352, -115, -54)),
}
CUT = {1: Fraction(8), 2: Fraction("10.09"), 3: Fraction("10.53")}


@lru_cache(None)
def verify(cap, wins, coeff):
    exponent = max([Fraction(0)] + [
        Fraction(valuation(coeff[0]) - valuation(c), k)
        for k, c in enumerate(coeff) if k and c
    ])
    threshold = CUT[cap]**3
    if not wins:
        assert below(coeff, threshold / dyadic(exponent))
    elif cap == 1:
        assert exponent == 9 and sum(map(abs, coeff[1:])) <= coeff[0]
    else:
        assert exponent == 8 and coeff == TOP[cap][1]
        # D(0)>0. A negative value proves a lower bound via a real root.
        u = (-256 if cap == 2 else 256) / threshold
        assert sum(c*u**k for k, c in enumerate(coeff)) < 0


def run():
    counts = [0] * 4
    maxima = [set() for _ in range(4)]
    for word in ((A,A,A), (A,A,C), (A,C,C), (C,C,C)):
        sets = [list(options(word,t,i)) for t,b in enumerate(word) for i in b]
        for slots in product(*sets):
            delays = "".join(str(d) for d, _ in slots)
            coeff = determinant(transfer(word, slots))
            for cap in range(max(1, int(max(delays))), 4):
                counts[cap] += 1
                if cap == 1:
                    wins = word == (A,A,A) and all(
                        delays[i:i+2] in ("10","01") for i in (2,6,10)
                    )
                else:
                    wins = word == (A,A,C) and delays == TOP[cap][0]
                verify(cap, wins, coeff)
                if wins:
                    maxima[cap].add(min(delays, delays[4:]+delays[:4], delays[8:]+delays[:8]))
    assert counts[1:] == [1344, 3392, 107892]
    assert list(map(len, maxima[1:])) == [24, 1, 1]
    for cap in (1, 2, 3):
        print(f"Cap {cap}: {counts[cap]} programs, {len(maxima[cap])} maximizing classes")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    run()
