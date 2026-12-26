"""Independent finite checks for the delayed ternary projection.

Python 3.10+ with the standard library. No floating-point values are used
to group exact products, compute the entropy, or compare the two costs.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from argparse import ArgumentParser
from pathlib import Path
import csv


def integers(n):
    return [sum(x * 3**j for j, x in enumerate(w))
            for w in product(range(2), repeat=n)]


def check_table(n, delay):
    words = integers(n)
    scale = 3**delay
    histogram = Counter(u + scale * v for u in words for v in words)
    total = 4**n
    assert sum(histogram.values()) == total
    lost = 0
    for count in histogram.values():
        assert count & (count - 1) == 0
        lost += count * (count.bit_length() - 1)
    bits = Fraction(2 * n) - Fraction(lost, total)
    assert bits == Fraction(3 * n + min(n, delay), 2)
    assert len(histogram) == 4**min(n, delay) * 3**max(n - delay, 0)
    if n <= delay:
        assert len(histogram) == total
    if n:
        by_count = 2**bits.numerator < 3**(n * bits.denominator)
        by_threshold = 2**(3 * n + delay) < 3**(2 * n)
        assert by_count == by_threshold
    return n, delay, total, len(histogram), str(bits)


def switch(delay):
    n = 1
    while 3**(2 * n) < 2**(3 * n + delay):
        n += 1
    assert 3**(2 * n) > 2**(3 * n + delay)
    assert 5 * delay < n <= 6 * delay
    return n


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run Python without optimization.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--tables', type=Path, help='Create a new directory for both tables.')
    args = parser.parse_args()
    table = [check_table(n, delay) for n in range(10) for delay in range(13)]
    thresholds = [switch(delay) for delay in range(1, 257)]
    if args.tables:
        args.tables.mkdir()
        with (args.tables / 'counts.tsv').open('x', encoding='utf-8', newline='') as f:
            out = csv.writer(f, delimiter='\t', lineterminator='\n')
            out.writerow(['length', 'delay', 'words', 'products', 'entropy_bits'])
            out.writerows(table)
        with (args.tables / 'switches.tsv').open('x', encoding='utf-8', newline='') as f:
            out = csv.writer(f, delimiter='\t', lineterminator='\n')
            out.writerow(['delay', 'first_correct_length'])
            out.writerows(enumerate(thresholds, 1))
    print('PASS', len(table), 'exact histograms,', sum(r[2] for r in table), 'words,')
    print('multiplicity, product count, exact entropy and winner.')
    print('PASS', len(thresholds), f'switches, including N=12 at n={thresholds[11]}')
