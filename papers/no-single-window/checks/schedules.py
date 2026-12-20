#!/usr/bin/env python3
"""Mixed radix schedules, nested addresses and the two pieces of each row."""

from collections import Counter
from dataclasses import dataclass
from itertools import product

from layers import (
    Stage, alphabet, chain_count, construct, evaluate, shifted_sum, visible_word,
)


@dataclass(frozen=True)
class Schedule(Stage):
    rows: int
    prescribed: tuple[tuple[int, int], ...]

    @property
    def m(self):
        return self.rows

    def starts(self):
        return iter(self.prescribed)


def stages(old, first, depth, width):
    """Use short delays with the exact divisibility and size conditions."""
    r = sum(old)
    period = r**2 + r
    columns = [i for i in range(1, first - r) if (i - 1) % period < r**2]
    limits = []
    delays = []
    delay = first
    for level in range(depth):
        d = 2 ** (depth - level - 1)
        rows = r**2 + period * sum(2**s * w for s, w in enumerate(limits))
        addresses = {}
        for digits in product(*(range(w + 1) for w in limits)):
            shift = sum(n * x for n, x in zip(delays, digits))
            advance = period * sum(2**s * x for s, x in enumerate(digits))
            for u in columns:
                start = (u - 1) % period + advance
                assert 0 <= start < rows and u + shift not in addresses
                addresses[u + shift] = d * start
        stage = Schedule(d, old + tuple(delays), delay, rows, tuple(addresses.items()))
        used = set()
        for u, start in addresses.items():
            for e in stage.offsets:
                assert 1 <= u + e <= delay
                if e and u + e in addresses:
                    assert addresses[u + e] >= start + d
                assert (start, u + e) not in used
                used.add((start, u + e))
        yield stage
        limits.append(d * rows + width + 2)
        delays.append(delay)
        delay *= limits[-1] + 3


def recover_address(stage, word):
    active = dict(stage.starts())
    assert max(word, default=0) <= stage.delay
    incoming = {}
    released = {}
    for i, (a, c) in word.items():
        if c:
            assert i in active
            incoming[i] = min(stage.d, c)
        released[i] = (a, c - incoming.get(i, 0))
    return construct(stage, incoming, released)


def check_nested(depth, samples=None):
    stack = list(stages((1,), 4, depth, 3))
    inner, outer = stack[0], stack[-1]
    assert tuple(dict(inner.starts())) == (1,)
    # One base column occurs three times, with a final incomplete row.
    positions = (1, 5, 9)
    total = sum(stage.t for stage in stack)
    last = total + positions[-1]
    shifts = outer.offsets + tuple(outer.delay + e for e in outer.offsets)
    fixed = None
    cases = 0
    if samples is None:
        samples = product(range(inner.d + 1), product(alphabet(inner.d), repeat=3))
    for p, word in samples:
        raw, centre = construct(inner, {1: p}, dict(zip(positions, word)))
        centres = [centre]
        for stage in stack[1:]:
            raw, centre = recover_address(stage, raw)
            centres.append(centre)
        if fixed is None:
            fixed = centres
        assert centres == fixed
        visible = dict(zip(positions, visible_word(p, word)))
        terms = [(total, evaluate(visible, inner.offsets))]
        length = total
        for stage, centre in zip(stack, centres):
            length -= stage.t
            terms.append((length, centre))
        actual = evaluate(raw, shifts)
        assert {i: x for i, x in actual.items() if i <= last} == shifted_sum(terms, last)
        cases += 1
    print(f"depth {depth}  {cases} complete representations through position {last}")


def column_words(d, height, base):
    # The common coefficient is lambda = (B+1)/B. Clear its denominator.
    return {
        tuple(base * a + (base + 1) * s for a, s in visible_word(p, word))
        for p in range(d + 1) for word in product(alphabet(d), repeat=height)
    }


def blocks(d, height, length, base):
    letters = column_words(d, height, base)
    zero = (0,) * height
    result = {zero: ()}
    for _ in range(length):
        result = {
            tuple(x * base + y for x, y in zip(v, col)): word + (col,)
            for v, word in result.items() for col in letters
        }
    return result


def check_rows(d, base, n, q, s):
    first = blocks(d, q + 1, s, base)
    second = blocks(d, q, n - s, base)
    fibres = Counter()
    for x, y in product(first, second):
        value = 0
        for i in range(q):
            value = base**n * value + x[i] * base**(n - s) + y[i]
        value = value * base**s + x[-1]
        # Rebuild the scalar in row order directly from the column digits.
        direct = 0
        for i in range(q + 1):
            for col in first[x] + second[y]:
                if i < len(col):
                    direct = direct * base + col[i]
        assert direct == value
        fibres[value] += 1
    stats = len(first) * len(second), len(fibres), max(fibres.values())
    if (d, base, n, q, s) == (4, 6, 2, 2, 1):
        assert stats == (475057, 66221, 36)
    print(f"d={d} B={base} N={n} q={q} s={s}  pairs, sums, maximum fibre {stats}")


def main():
    if not __debug__:
        raise RuntimeError("Run this script without the Python -O option")
    check_nested(2)
    check_nested(3, [(0, ((0, 0),) * 3), (4, ((0, 4), (1, 3), (0, 4)))])
    for old, first, depth in [((1,), 8, 3), ((1, 3), 32, 2), ((2, 5), 128, 2)]:
        choices = [len(s.prescribed) for s in stages(old, first, depth, 3)]
        print(f"offsets {old}  checked columns per level {choices}")
    for s in range(3):
        check_rows(1, 6, 3, 2, s)
        check_rows(2, 6, 3, 0, s)
    check_rows(4, 6, 2, 2, 1)
    assert chain_count(2, 5) == 8889 > 6**5
    assert chain_count(2, 6) == 45417 < 6**6
    assert 8889 * 45417 > 6**11
    print("PASS")


if __name__ == "__main__":
    main()
