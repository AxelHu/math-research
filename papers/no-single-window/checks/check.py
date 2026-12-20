#!/usr/bin/env python3
"""Exact finite checks for No single dimension rate window.

Run with Python 3.10 or later. No third-party packages are required.
Bit zero in a row represents column one of the paper.
"""

from dataclasses import dataclass
from itertools import product
from random import Random


A3 = ((0, 0), (1, 0), (0, 1))
A5 = {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}
BASE = 6


@dataclass(frozen=True)
class Example:
    """Integer data for one delayed factor of the finite product."""

    previous: tuple[int, ...]
    delay: int

    @property
    def offsets(self):
        sums = [0]
        for gap in self.previous:
            assert gap > sums[-1]
            sums += [gap + offset for offset in sums]
        return tuple(sums)

    @property
    def r(self):
        return sum(self.previous)

    @property
    def rows(self):
        return self.r**2

    @property
    def k(self):
        return self.delay // 2

    @property
    def numerator(self):
        # Compute the rational parameter from its product definition.
        result = 1
        for gap in self.previous:
            result *= BASE**gap + 1
        assert result == sum(BASE ** (self.r - e) for e in self.offsets)
        return result


def starting_masks(example):
    """Return a bit mask for each row of starts, checking all prefix counts."""
    period = example.rows + example.r
    starts = [0] * example.rows
    count = 0
    for index in range(example.k):
        row = index % period
        if row < example.rows:
            starts[row] |= 1 << index
            count += 1
        assert count * period >= example.rows * (index + 1)
    assert sum(starts).bit_count() == count
    return starts


def rows_of_word(example, starts, target):
    """Construct the rows before the final free row, using the given final bits."""
    assert example.k + example.r < example.delay
    assert (target & ~sum(starts)) == 0
    previous = 0
    started = 0
    for row, new in enumerate(starts):
        assert (new & started) == 0
        initial = new & target
        if (example.rows - 1 - row) % 2:
            initial ^= new
        current = (started ^ previous) | initial
        first_digits = 0
        assigned = 0
        for offset in example.offsets:
            positions = new << offset
            assert (assigned & positions) == 0
            if offset > 0:
                assert (positions & current) == 0
            assigned |= positions
            first_digits |= (new ^ initial) << offset
        assert assigned.bit_length() < example.delay
        assert (first_digits & current) == 0
        started |= new
        yield first_digits, current
        previous = current
    assert previous == target


def base_integer(digits):
    """Evaluate digits in order, most significant first."""
    value = 0
    for digit in digits:
        value = BASE * value + digit
    return value


def row_integer(mask, length):
    return base_integer((mask >> i) & 1 for i in range(length))


def exhaust_release(example):
    """Compare the raw and regrouped sums after clearing their denominators."""
    n, r, m, k = example.delay, example.r, example.rows, example.k
    t = m * n
    old = example.numerator
    starts = starting_masks(example)
    active = [u for u in range(k) if u % (m + r) < m]
    assert sum(starts) == sum(1 << u for u in active)
    # Multiply both sides of the finite identity by B^(T+k+N+r).
    centre = sum(
        old * BASE ** (t + k + n - row * n - u - 1)
        for u in active
        for row in range(u % (m + r), m)
    )
    new = old * (BASE**n + 1)
    words = set()
    prefixes = set()
    total = 0
    for choices in product((0, 1), repeat=len(active)):
        target = sum(bit << u for bit, u in zip(choices, active))
        incoming = row_integer(target, k)
        a_head = c_head = 0
        for a_row, c_row in rows_of_word(example, starts, target):
            a_head = a_head * BASE**n + row_integer(a_row, n)
            c_head = c_head * BASE**n + row_integer(c_row, n)
        assert (a_head, c_head) not in prefixes
        prefixes.add((a_head, c_head))

        for tail in product(A3, repeat=k):
            a_tail = base_integer(a for a, c in tail)
            c_tail = base_integer(c for a, c in tail)
            raw = (
                (a_head * BASE**k + a_tail) * BASE ** (n + r)
                + (c_head * BASE**k + c_tail) * new
            )
            middle = a_tail * BASE**r + old * (c_tail + incoming)
            assert raw == centre + middle * BASE**n + old * c_tail

            effective = tuple(
                (a, c + ((target >> u) & 1)) for u, (a, c) in enumerate(tail)
            )
            assert all(letter in A5 for letter in effective)
            words.add(effective)
            total += 1

    assert len(prefixes) == 2 ** len(active)
    assert total == 2 ** len(active) * 3**k
    for h in range(1, k + 1):
        count = sum(u < h for u in active)
        assert len({word[:h] for word in words}) == 5**count * 3 ** (h - count)
    print(f"Release N={n} r={r} M={m} k={k}  "
          f"{total} representations, {len(words)} effective words")


def exhaust_upper(example, length):
    """Check the fine truncation and every coarse prefix, including crossings."""
    n, r, old = example.delay, example.r, example.numerator
    new = old * (BASE**n + 1)
    assert length >= n
    total = 0
    for raw in product(A3, repeat=length):
        first, second = zip(*raw)
        delayed = (0,) * n + second
        effective = tuple((a, c + p) for (a, c), p in zip(raw, delayed))
        assert all(letter in A5 for letter in effective)
        lhs = base_integer(first) * BASE ** (n + r) + new * base_integer(second)
        discarded = old * base_integer(delayed[length:])
        prefix = 0
        # Here the integer prefix represents a point of the B^(-i-r) lattice.
        for i, (a, c) in enumerate(effective, 1):
            prefix = prefix * BASE + a * BASE**r + old * c
            residual = lhs - prefix * BASE ** (length + n - i)
            assert 0 <= residual < BASE ** (length + n + r - i)
        assert residual == discarded
        assert discarded < BASE ** (n + r)
        total += 1
    print(f"Upper N={n} r={r} m={length}  {total} words, all {length} prefixes")


# Lift a row of binary digits to the same polynomial evaluated at 256.
# The coefficients in the row identity stay below 256, so there are no carries.
EXPAND_BYTE = tuple(
    bytes((octet >> i) & 1 for i in range(8)) for octet in range(256)
)


def lift(mask):
    octets = mask.to_bytes((mask.bit_length() + 7) // 8, "little")
    return int.from_bytes(b"".join(EXPAND_BYTE[value] for value in octets), "little")


def check_actual_second_stage():
    """Check the genuine second stage without allocating an array of T digits."""
    first_gap = 16
    example = Example((first_gap,), 2**first_gap)
    starts = starting_masks(example)
    active = sum(starts)
    shifts = sum(256**offset for offset in example.offsets)
    assert 2 * len(example.offsets) + 1 < 256
    random = Random(234)
    alternating = ((1 << example.k) - 1) // 3
    targets = [0, active, alternating & active, random.getrandbits(example.k) & active]
    for target in targets:
        previous = 0
        begun = 0
        for row, (a, c) in enumerate(rows_of_word(example, starts, target)):
            begun |= starts[row]
            assert lift(a) + shifts * (lift(c) + previous) == shifts * lift(begun)
            previous = lift(c)
        assert previous == lift(target)
        assert begun == active
    print(f"Actual j=2 N={example.delay} T={example.rows * example.delay}  "
          f"{active.bit_count()}/{example.k} active columns, "
          f"{len(targets)} patterns, {example.rows} rows each")


def main():
    if not __debug__:
        raise RuntimeError("Run this script without the Python -O option")
    assert {(a, c + p) for a, c in A3 for p in (0, 1)} == A5
    for length in (4, 9):
        exhaust_upper(Example((1,), 4), length)
    for example in (Example((1,), 12), Example((2,), 10), Example((1, 2), 8)):
        exhaust_release(example)
    check_actual_second_stage()
    print("PASS")


if __name__ == "__main__":
    main()
