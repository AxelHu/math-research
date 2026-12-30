"""Check the explicit six-column obstruction, using only the Python standard library."""
from itertools import product
from math import comb


def tau(row):
    return sum(row) % 2


def read(row, index, partner):
    return (row[index] + 2 * partner * tau(row)) % 4


def main():
    positive = [(0, 0, 0), (1, 1, 1), (3, 3, 3)]
    negative = [(1, 3, 0), (3, 0, 1), (0, 1, 3)]
    rows = list(product(range(4), repeat=3))
    patterns = set()
    for i, partner in product(range(3), range(2)):
        p = [read(row, i, partner) for row in positive]
        n = [read(row, i, partner) for row in negative]
        assert sorted(n) == sorted(p) == [0, 1, 3]
        match = tuple(n.index(a) for a in p)
        patterns.add(match)
        print(f'column {(i+1, partner)}   +{p}  -{n}   matching {match}')
        for x in rows:
            for y in rows:
                s = tuple((a+b) % 4 for a, b in zip(x, y))
                assert read(s, i, partner) == (read(x, i, partner) + read(y, i, partner)) % 4
    assert len(patterns) == 6

    # On the full row group, the paired columns give equal low bits
    # and high bits differing by the same function tau.
    for row in rows:
        for i in range(3):
            a, b = (read(row, i, j) for j in (0, 1))
            assert a % 2 == b % 2
            assert (a // 2 + b // 2) % 2 == tau(row)
        assert sum(read(row, i, 0) % 2 for i in range(3)) % 2 == tau(row)

    mass = sum(map(tau, positive)) - sum(map(tau, negative))
    assert mass == 2
    assert comb(mass, 2) % 2 == 1
    print(f'Obstruction: signed tau mass {mass}, diagonal area {comb(mass, 2) % 2} modulo 2.')


if __name__ == '__main__':
    main()
