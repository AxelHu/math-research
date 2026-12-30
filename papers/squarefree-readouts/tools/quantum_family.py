"""Exact modular checks for the p-dimensional sum-game strategy.

No complex floating point or dense Hilbert-space matrix is used. We compare
the exponents of p^2-th roots of unity and the changes of basis labels.
"""
from itertools import product
from math import comb

from primary_family import example, tau


def weights(p):
    """P(u,v) with v P(u,v) the p-adic binomial carry."""
    return [[sum((comb(p, k) // p) * u**k * v**(p-1-k)
                 for k in range(1, p)) % p for v in range(p)] for u in range(p)]


def payoff(row, p):
    r = tau(row, p)
    local = sum((x % p) * sum((x // p + a*r) % p != 0 for a in range(p))
                for x in row)
    num = -pow(r, p, p*p) - local
    assert num % p == 0
    return (num // p) % p


def check(p):
    P = weights(p)
    q = p * p
    R = [pow(t, p, q) for t in range(p)]
    for t, v in product(range(p), repeat=2):
        assert (R[(t+v) % p] - R[t] - R[v] - p * v * P[t][v]) % q == 0
        # Local p-th power, with low digit one.  All other powers are scalar multiples.
        phase = sum(-(v != 0) - p * P[(t+j*v) % p][v] for j in range(p))
        assert phase % q == 0
    for s, r, z, g in product(range(p), repeat=4):
        phase = sum(P[(z+a*s) % p][(g+a*r) % p] for a in range(p))
        assert (phase + P[s][r]) % p == 0
    plus, minus = example(p)
    defect = sum(payoff(x, p) for x in plus) - sum(payoff(x, p) for x in minus)
    assert defect % p == p-1

    # A direct all-state and all-input check for the two smallest primes.
    if p in (2, 3):
        states = []
        for s, *z in product(range(p), repeat=4):
            ket = tuple((x+a*s) % p for x in z for a in range(p))
            states.append((ket, R[s]))
        amplitude = dict(states)
        assert len(amplitude) == p**4
        for row in product(range(q), repeat=3):
            r = tau(row, p)
            question = [(x % p, (x // p + a*r) % p) for x in row for a in range(p)]
            goal = p * payoff(row, p)
            for ket, angle in states:
                out = []; total = angle
                for t, (f, h) in zip(ket, question):
                    out.append((t+h) % p)
                    total += -f * (h != 0) - p * f * P[t][h]
                assert (total - amplitude[tuple(out)] - goal) % q == 0
    print(f'p={p}, obstruction={defect % p}, all local identities pass.')


if __name__ == '__main__':
    for prime in (2, 3, 5, 7, 11, 13, 17):
        check(prime)
