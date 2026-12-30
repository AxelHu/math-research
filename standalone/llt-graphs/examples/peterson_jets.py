"""Three-current PBW components and the sharp five-factor obstruction.

All ranks use the prime in truncated_ballot. Prime-field quotient dimensions
are upper bounds in characteristic zero. The lower bounds in the paper are
independent of these calculations.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import factorial, prod
from sys import argv

from truncated_ballot import PRIME, Quotient, add


def compositions(n, length):
    if length == 1:
        yield (n,)
        return
    for k in range(n+1):
        for tail in compositions(n-k, length-1):
            yield (k,) + tail


@cache
def coefficient_rows(degrees, r):
    """Coefficients of the three current series raised to given powers.

    Divide each power by its factorial. A basis monomial is the tuple of
    multiplicities for the r current indices within each of the three roots.
    """
    output = defaultdict(dict)
    for blocks in product(*(compositions(d, r) for d in degrees)):
        exponents = sum(blocks, ())
        degree = sum(i % r * x for i, x in enumerate(exponents))
        output[degree][exponents] = pow(prod(factorial(x) for x in exponents), -1, PRIME)
    return output


def component(a, b, r, degrees):
    """Quotient by all monomial multiples of the indicated coefficient rows."""
    assert max(sum(degrees), a, b) < PRIME
    if degrees[0] > a or degrees[1] > b or sum(degrees) > a+b:
        return []
    basis = coefficient_rows(degrees, r)
    indices = {j: {m: i for i, m in enumerate(row)} for j, row in basis.items()}
    spaces = {j: Quotient(len(row)) for j, row in basis.items()}
    for part in product(*(range(d+1) for d in degrees)):
        power = sum(part)
        cap = a if part[0] == power else b if part[1] == power else a+b
        if power*r <= cap:
            continue
        rest = tuple(x-y for x, y in zip(degrees, part))
        for j, relation in coefficient_rows(part, r).items():
            if power+j <= cap:
                continue
            for k, others in coefficient_rows(rest, r).items():
                position = indices[j+k]
                space = spaces[j+k]
                for multiple in others:
                    if len(space.pivots) == space.size:
                        break
                    row = {}
                    for monomial, c in relation.items():
                        exponent = tuple(x+y for x, y in zip(multiple, monomial))
                        row[position[exponent]] = c
                    space.kill(row)
    result = [spaces[i].size - len(spaces[i].pivots) for i in range(len(spaces))]
    while result and not result[-1]:
        result.pop()
    return result


def colour_count(a, b, r):
    counts = Counter({(0, 0, 0): 1})
    total = 1
    for i in range(1, r+1):
        cap = (a+b+r-i)//r
        right = (b+r-i)//r
        left = cap-right
        total *= (left+1)*(right+1)*(cap+2)//2
        old, counts = counts, Counter()
        for x in range(left+1):
            for y in range(right+1):
                for z in range(cap+1-x-y):
                    for (j, k, l), size in old.items():
                        counts[j+x, k+y, l+z] += size
    assert sum(counts.values()) == total
    return counts


def check_weights(r, maximum):
    for p in range(maximum+1):
        count = total = 0
        for a in range(p//2+1):
            b = p-a
            target = colour_count(a, b, r)
            for x, y in product(range(a+1), range(b+1)):
                for z in range(p-x-y+1):
                    triple = x, y, z
                    observed = sum(component(a, b, r, triple))
                    assert observed == target[triple], (a, b, r, triple, observed, target[triple])
                    count += 1
                    total += observed
            coefficient_rows.cache_clear()
        print("PBW", r, p, count, total, flush=True)


# The seven basis elements are 1, P, P^2, P^3, P^4, Q, PQ.
# Multiplication by Q uses Q^2 = -P^4/3.
TIMES_P = {0: (1, 1), 1: (2, 1), 2: (3, 1), 3: (4, 1), 5: (6, 1)}
TIMES_Q = {0: (5, 1), 1: (6, 1), 5: (4, -pow(3, -1, PRIME))}
DEGREE = (0, 1, 2, 3, 4, 2, 3)


def act(v, table):
    """Act by the sum of four operators on the tensor basis."""
    out = {}
    for monomial, value in v.items():
        for i, digit in enumerate(monomial):
            if digit in table:
                new, factor = table[digit]
                key = monomial[:i] + (new,) + monomial[i+1:]
                add(out, {key: value*factor})
    return out


def cycle(d):
    """Eliminate the last P,Q pair and impose its three relations."""
    basis = list(product(range(7), repeat=d-1))
    degrees = [sum(DEGREE[i] for i in t) for t in basis]
    indices = {t: j for j, t in enumerate(basis)}
    quotient = Quotient(len(basis))
    for t in basis:
        p2 = act(act({t: 1}, TIMES_P), TIMES_P)
        p4 = act(act(p2, TIMES_P), TIMES_P)
        r1 = act(p2, TIMES_Q)
        r2 = p4.copy()
        add(r2, act(act({t: 1}, TIMES_Q), TIMES_Q), 3)
        r3 = act(p4, TIMES_P)
        for relation in (r1, r2, r3):
            quotient.kill({indices[key]: value for key, value in relation.items()})
    sizes = Counter(v for j, v in enumerate(degrees) if j not in quotient.pivots)
    return [sizes[i] for i in range(max(sizes)+1)]


def returns(d):
    steps = ((0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1))
    counts = Counter({(0, 0): 1})
    for _ in range(d):
        old, counts = counts, Counter()
        for i, j in steps:
            for (a, b), n in old.items():
                counts[a+i, b+j] += n
    return counts[0, 0]


if __name__ == "__main__":
    print("prime", PRIME)
    for d in range(2, 6):
        dimensions = cycle(d)
        expected = returns(d)
        print("cycle", d, expected, sum(dimensions), dimensions, flush=True)
        assert sum(dimensions) == expected + (d == 5)
    sample = component(5, 4, 3, (2, 2, 3))
    assert sum(sample) == colour_count(5, 4, 3)[2, 2, 3] == 83
    print("sample", 5, 4, 3, (2, 2, 3), sample, flush=True)
    if len(argv) > 1:
        check_weights(int(argv[1]), int(argv[2]))
