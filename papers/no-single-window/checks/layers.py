#!/usr/bin/env python3
"""Finite tests of the iterated windows and the critical chain count.

Use Python 3.10 or later. Exponents in the sparse polynomials are positive
digit positions. The variable stands for 1/B, so polynomial identities
check every integer base simultaneously.
"""

from dataclasses import dataclass
from itertools import product
from random import Random


def alphabet(d):
    return tuple((a, c) for a in (0, 1) for c in range(d + 1 - a))


def chain_count(d, length):
    return (d + 1) * (2 * d + 1) ** length - d * (2 * d - 1) ** length


def visible_word(incoming, word):
    result = []
    for a, c in word:
        result.append((a, incoming + c))
        incoming = c
    return tuple(result)


def check_chains():
    """Count all images directly, including collisions along alternating lines."""
    inspected = 0
    for d in range(1, 9):
        letters = alphabet(d)
        for length in range(6):
            if (d + 1) * len(letters) ** length > 350_000:
                break
            images = set()
            for word in product(letters, repeat=length):
                for incoming in range(d + 1):
                    code = 0
                    for a, c in visible_word(incoming, word):
                        assert a + c <= 2 * d
                        code = code * (4 * d + 2) + (2 * d + 1) * a + c
                    images.add(code)
                    inspected += 1
            assert len(images) == chain_count(d, length)
        for n in range(1, 33):
            difference = chain_count(d, n) ** 2
            difference -= chain_count(d, n - 1) * chain_count(d, n + 1)
            assert difference == 4 * d * (d + 1) * (4 * d**2 - 1) ** (n - 1)
    print(f"Chains  {inspected} raw words, strict log concavity through n=32")


def check_saturation():
    for h in range(1, 9):
        d = 2**h
        letters = sorted(alphabet(d), key=lambda pair: (pair[1], pair[0]))
        for base in range(6, min(200, len(letters)) + 1):
            chosen = letters[:base]
            assert len(set(chosen)) == base
            assert max(c for a, c in chosen) == (base - 1) // 2
            assert all(a + c <= d and c < base for a, c in chosen)
    print("Saturated subalphabets  h=1..8, 6 <= B <= min(200, 2^(h+1)+1)")


def injection(d, target):
    """Recover one d-step injection ending at the required value."""
    result = []
    z = target
    for step in range(d, 0, -1):
        epsilon = int(z == 0)
        previous = step - z - epsilon
        assert 0 <= previous < step
        assert 0 <= z <= d - epsilon
        result.append((z, epsilon))
        z = previous
    assert z == 0
    return tuple(reversed(result))


def check_injections():
    for d in range(1, 65):
        reached = {0}
        for step in range(1, d + 1):
            reached = {
                step - previous - epsilon
                for previous in reached
                for epsilon in (0, 1)
                if 0 <= step - previous - epsilon <= d - epsilon
            }
            assert reached == set(range(step + 1))
        for p in reached:
            previous = 0
            for step, (z, epsilon) in enumerate(injection(d, p), 1):
                assert previous + z + epsilon == step
                previous = z
            assert previous == p
    print("Injection  all terminal values and intermediate sets for d=1..64")


@dataclass(frozen=True)
class Stage:
    d: int
    gaps: tuple[int, ...]
    delay: int

    @property
    def r(self):
        return sum(self.gaps)

    @property
    def m(self):
        return self.r**2

    @property
    def k(self):
        return self.delay - self.r - 1

    @property
    def t(self):
        return self.d * self.m * self.delay

    @property
    def offsets(self):
        offsets = [0]
        for gap in self.gaps:
            assert gap > offsets[-1]
            offsets += [e + gap for e in offsets]
        assert offsets[-1] == self.r
        return tuple(offsets)

    def starts(self):
        count = 0
        for u in range(1, self.k + 1):
            b = (u - 1) % (self.m + self.r)
            if b < self.m:
                count += 1
                yield u, self.d * b
            assert count * (self.m + self.r) >= u * self.m


def add_at(poly, position, value):
    if value:
        poly[position] = poly.get(position, 0) + value


def evaluate(address, shifts):
    """Return A + sum(X^e C) over the specified set of shifts e."""
    value = {}
    for position, (a, c) in address.items():
        add_at(value, position, a)
        if c:
            for e in shifts:
                add_at(value, position + e, c)
    return value


def shifted_sum(parts, limit):
    value = {}
    for offset, part in parts:
        for i, coefficient in part.items():
            if offset + i <= limit:
                add_at(value, offset + i, coefficient)
    return value


def construct(stage, incoming, release):
    """Build the raw word and check its full polynomial, including the last delay."""
    d, n = stage.d, stage.delay
    offsets = stage.offsets
    active = dict(stage.starts())
    assert incoming.keys() <= active.keys()
    a_digits = {}
    c_digits = {}
    prescribed = {}
    for u, start in active.items():
        p = incoming.get(u, 0)
        alternations = d * stage.m - start - d
        initial_target = p if alternations % 2 == 0 else d - p
        previous = 0
        for row, (z, epsilon) in enumerate(injection(d, initial_target), start):
            position = row * n + u
            c_digits[position] = z
            for e in offsets:
                assert position + e not in a_digits
                a_digits[position + e] = epsilon
            prescribed[position] = (0, row - start + 1)
            previous = z
        for row in range(start + d, d * stage.m):
            position = row * n + u
            previous = d - previous
            c_digits[position] = previous
            prescribed[position] = (0, d)
        assert previous == p

    # Verify the stronger requirement that shifted compensations land on zero C.
    for position in a_digits:
        u = (position - 1) % n + 1
        row = (position - 1) // n
        is_own_start = u in active and active[u] <= row < active[u] + d
        if not is_own_start:
            assert c_digits.get(position, 0) == 0
    address = {
        pos: (a_digits.get(pos, 0), c_digits.get(pos, 0))
        for pos in a_digits.keys() | c_digits.keys()
        if a_digits.get(pos, 0) or c_digits.get(pos, 0)
    }
    assert all(i <= stage.t for i in address)
    for i, pair in release.items():
        assert i >= 1
        if pair != (0, 0):
            address[stage.t + i] = pair
    assert all(a in (0, 1) and 0 <= c <= d - a for a, c in address.values())

    # Independently evaluate A + lambda*(1+X^N)*C on the complete raw address.
    all_shifts = offsets + tuple(n + e for e in offsets)
    actual = evaluate(address, all_shifts)
    centre = evaluate(prescribed, offsets)
    expected = centre.copy()
    for i, (a, c) in release.items():
        add_at(expected, stage.t + i, a)
        for e in offsets:
            add_at(expected, stage.t + i + e, c)
            add_at(expected, stage.t + i + n + e, c)
    for u, p in incoming.items():
        for e in offsets:
            add_at(expected, stage.t + u + e, p)
    assert actual == expected
    return address, centre


def embed_finite_word(stage, word):
    """Pass one inner word through the first complete active block of its parent."""
    assert max(word, default=0) <= min(stage.m, stage.k)
    incoming = {}
    release = {}
    for i, (a, c) in word.items():
        p = max(0, c - stage.d + a)
        assert p <= stage.d
        incoming[i] = p
        release[i] = (a, c - p)
    return construct(stage, incoming, release)


def exhaust_nested():
    """Exhaust a two-stage example with a partial third row."""
    inner = Stage(2, (1,), 4)
    outer = Stage(1, (1, 4), 64)
    assert list(inner.starts()) == [(1, 0)]
    length = 9
    assert inner.t + length <= outer.m
    total = outer.t + inner.t
    last = total + length
    full_shifts = outer.offsets + tuple(outer.delay + e for e in outer.offsets)
    codes = set()
    centres = None
    inspected = 0
    for p in range(inner.d + 1):
        for word in product(alphabet(inner.d), repeat=3):
            release = dict(zip((1, 5, 9), word))
            raw, x_inner = construct(inner, {1: p}, release)
            address, x_outer = embed_finite_word(outer, raw)
            if centres is None:
                centres = x_inner, x_outer
            assert centres == (x_inner, x_outer)
            visible = visible_word(p, word)
            codes.add(visible)
            target = evaluate(dict(zip((1, 5, 9), visible)), inner.offsets)
            prediction = shifted_sum(
                [(0, x_outer), (outer.t, x_inner), (total, target)], last
            )
            actual = evaluate(address, full_shifts)
            assert {i: c for i, c in actual.items() if i <= last} == prediction
            inspected += 1
    assert len(codes) == chain_count(inner.d, 3)
    print(f"Nested  {inspected} representations, {len(codes)} visible words, "
          f"all coefficients through position {last}")


def check_incomplete_rows():
    """Test all terminal residues in a short window and all active columns."""
    stage = Stage(2, (1,), 6)
    active = dict(stage.starts())
    assert set(active) == {1, 3}
    inspected = 0
    for length in range(1, 12):
        columns = [u for u in active if u <= length]
        positions = [i for i in range(1, length + 1)
                     if (i - 1) % stage.delay + 1 in active]
        codes = set()
        for targets in product(range(stage.d + 1), repeat=len(columns)):
            incoming = dict(zip(columns, targets))
            for letters in product(alphabet(stage.d), repeat=len(positions)):
                release = dict(zip(positions, letters))
                construct(stage, incoming, release)
                visible = []
                for i, (a, c) in release.items():
                    if i <= stage.delay:
                        predecessor = incoming[i]
                    else:
                        predecessor = release[i - stage.delay][1]
                    visible.append((a, c + predecessor))
                codes.add(tuple(visible))
                inspected += 1
        expected = 1
        for u in active:
            chain_length = len(range(u, length + 1, stage.delay))
            expected *= chain_count(stage.d, chain_length)
        assert len(codes) == expected
    print(f"Incomplete rows  {inspected} representations for lengths 1..11")


def check_overlapping_offsets():
    """Stress nontrivial old subset sums, gaps, and several successive periods."""
    random = Random(234)
    for d in (1, 2, 4, 8):
        stage = Stage(d, (1, 2, 4), 130)
        active = dict(stage.starts())
        assert len(active) < stage.k
        for prescribed in (0, d, None):
            incoming = {
                u: random.randrange(d + 1) if prescribed is None else prescribed
                for u in active
            }
            release = {i: random.choice(alphabet(d)) for i in range(1, 301)}
            construct(stage, incoming, release)
    print("Offsets  8 shifts, several periods, d=1,2,4,8, three patterns each")


def main():
    if not __debug__:
        raise RuntimeError("Run this script without the Python -O option")
    check_injections()
    check_saturation()
    check_chains()
    exhaust_nested()
    check_incomplete_rows()
    check_overlapping_offsets()
    print("PASS")


if __name__ == "__main__":
    main()
