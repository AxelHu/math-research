"""Check the cyclic-square family and diagonal obstruction over small primes.

Each row is a triple in (Z/p^2)^3.  No search or third-party dependency.
"""
from collections import Counter
from math import comb


def tau(row, p):
    return sum(row) % p


def read(row, i, a, p):
    return (row[i] + p * a * tau(row, p)) % (p * p)


def example(p):
    positive, negative = [], []
    for t in range(p):
        positive.extend(((1 + p * t, p * t, p * t), (0, t, -t % p)))
        negative.extend(((1 + p * t, t, (-1-t) % p), (0, p * t, p * t)))
    assert Counter(positive) & Counter(negative) == Counter([(0, 0, 0)])
    positive.remove((0, 0, 0))
    negative.remove((0, 0, 0))
    return positive, negative


def check(p):
    positive, negative = example(p)
    assert len(positive) == len(negative) == 2 * p - 1
    for i in range(3):
        for a in range(p):
            hist = lambda rows: Counter(read(x, i, a, p) for x in rows)
            assert hist(positive) == hist(negative)
            for row in positive + negative:
                y = read(row, i, a, p)
                assert y % p == row[i] % p
                assert y // p == (row[i] // p + a * tau(row, p)) % p
    mass = sum(tau(x, p) for x in positive) - sum(tau(x, p) for x in negative)
    assert mass == p and comb(mass, p) % p == 1
    print(f'p={p}, columns={3*p}, rows per sign={len(positive)}, '
          f'signed mass={mass}, obstruction=1')


if __name__ == '__main__':
    for prime in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        check(prime)
