"""Finite checks for One carry record for a whole fibre of circle multiplication.

Run with Python 3.10 or newer. The checks use integer or rational arithmetic.
They illustrate steps of the proof. The records sampled here are short
prefixes, not a numerical implementation of the proof's large constants.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, lcm, prod


def check(ok: bool, *context: object) -> None:
    if not ok:
        raise ArithmeticError(context)


def test_ordering(count: Counter) -> None:
    """Compare all ratios by integer powers, retaining repeated labels."""
    for values in product((0, 1, 2, 3, 4, 6), repeat=4):
        for d in range(2, 24):
            if prod(values) % d:
                continue
            weights = [1 + (i + v + d) % 4 for i, v in enumerate(values)]
            scale = lcm(*weights)
            remaining = list(range(len(values)))
            current = d
            previous = 1
            previous_choices = {}
            budget = Fraction(1)
            while remaining:
                check(prod(values[i] for i in remaining) % current == 0, d, values)
                choices = {}
                for i in remaining:
                    complement = prod(values[j] for j in remaining if i != j)
                    lost = current // gcd(current, complement)
                    check(values[i] % lost == 0, d, values, i)
                    check(lost % previous_choices.get(i, 1) == 0, d, values, i)
                    choices[i] = lost
                scores = {i: choices[i] ** (scale // weights[i]) for i in remaining}
                chosen = min(remaining, key=scores.get)
                score = scores[chosen]
                check(score >= previous, d, values)
                budget *= Fraction(score, previous) ** sum(weights[i] for i in remaining)
                previous = score
                previous_choices = choices
                current //= choices[chosen]
                remaining.remove(chosen)
            check(current == 1 and budget == d**scale, d, values)
            count["labelled plans"] += 1
            count["zero evaluations"] += int(0 in values)
            count["repeated evaluations"] += int(len(set(values)) < len(values))


def centred(numerator: int, denominator: int) -> int:
    """Numerator after reduction to [-1/2, 1/2)."""
    return (numerator + denominator // 2) % denominator - denominator // 2


def record(p: int, a: int, num: int, den: int, side: int) -> tuple[int, ...]:
    """Use a square contained in the first strip pair for the tested range."""
    q = a * p + 1
    code = []
    row = num
    for _ in range(side):
        z = row
        for _ in range(side):
            right = centred(-p*z, den)
            down = centred(-q*z, den)
            value, rem = divmod(a*right - centred(z, den) - down, den)
            check(rem == 0, p, a, num, den)
            code.append(value)
            z = down
        row = centred(-p*row, den)
    return tuple(code)


def test_fibres(count: Counter) -> None:
    side = 7
    for p, a, d in product(range(2, 9), range(2, 6), range(2, 20)):
        if gcd(d, p) != 1 or (a == 2 and gcd(d, p+1) != 1):
            continue
        q = a*p + 1
        precision = q**(2*(side-1))
        m = (precision + d - 1) // d
        check(d*(m-1) < precision <= d*m, p, a, d)
        den = d*m*6
        count["admissible triples"] += 1
        if gcd(d, q) > 1:
            count["denominators sharing a prime with Q"] += 1
        for t in (0, 1, m//2, m-2, m-1):
            seen = {}
            for digit in range(d):
                for offset in (0, 1, 3, 5):
                    num = 6*(m*digit + t) + offset
                    tail = ((d*num) % den)*m // den
                    fine = num*d*m // den
                    check(tail == t and fine == m*digit + t, p, a, d)
                    code = record(p, a, num, den, side)
                    check(seen.setdefault(code, fine) == fine, p, a, d, t, digit, offset)
                    count["finite observations"] += 1
            count["sampled tail cells"] += 1


@lru_cache(maxsize=None)
def factors(n: int) -> dict[int, int]:
    result = Counter()
    p = 2
    while p*p <= n:
        while n % p == 0:
            result[p] += 1
            n //= p
        p += 1
    if n > 1:
        result[n] += 1
    return dict(result)


@lru_cache(maxsize=None)
def cycle(g: int, d: int) -> tuple[int, ...]:
    check(gcd(g, d) == 1 and d > 1, g, d)
    values = [1]
    while (r := values[-1]*g % d) != 1:
        check(len(values) < d, g, d)
        values.append(r)
    return tuple(values)


def test_mask(g: int, d: int, h: int, count: Counter) -> None:
    values = cycle(g % d, d)
    n = len(values)
    if n == 1:
        return
    order = {p: len(cycle(g % p, p)) for p in factors(d)}
    used = {p: 1 for p in order}
    base = sum(centred(x, d)**2 for x in values)
    for ell, exponent in factors(n).items():
        part = ell**exponent
        u = pow(g, n//ell, d)
        mask = (u-1)**2
        active = {p for p, m in order.items() if m % part == 0}
        target = prod(p**factors(d)[p] for p in active)
        check(target == d // gcd(d, mask), g, d, ell)
        check(gcd(target, h) == 1, g, d, h, ell)
        projected = sum(centred(x*mask, d)**2 for x in values)
        check(projected <= 16*base, d, g, ell)
        count["prime masks"] += 1
        if target != d // gcd(d, u-1):
            count["second differences needed"] += 1
        if target == 1:
            check(u != 1 and mask % d == 0, g, d, ell)
            check(64*base >= d*d*n, g, d, ell)
            count["translation exits"] += 1
        else:
            projected_order = len(cycle(g % target, target))
            for p in active:
                used[p] *= part
                check(projected_order % order[p] == 0, d, g, ell)
            if target < d:
                count["proper nonempty masks"] += 1
    for p in order:
        check(order[p] % used[p] == 0, g, d, p)
    count["nontrivial square orders"] += 1


def test_masks(count: Counter) -> None:
    for p, d in product(range(2, 51), range(3, 201)):
        q = 2*p + 1
        if gcd(d, p*q) != 1:
            continue
        for g in (p*p, q*q):
            test_mask(g, d, p+1, count)
    for name in ("translation exits", "second differences needed", "proper nonempty masks"):
        check(count[name] > 0, name)


def test_examples(count: Counter) -> None:
    for length in range(3, 128, 2):
        p = 3**length
        b = (p-1)//2
        check(gcd(b, p+1) == 1 and p % b == 1 and (2*p+1) % b == 3, length)
        values = cycle(3, b)
        check(len(values) == length, length)
        energy_sum = sum(centred(x, b)**2 for x in values)
        check(energy_sum == (9**(length-1)-1)//8 + (b - 3**(length-1))**2, length)
        check(Fraction(energy_sum, b*b) == Fraction(b-1, 6*b), length)
        count["sharp orbits"] += 1
    for d, k in product(range(3, 104, 2), (2, 3, 7, 101, 10007, 2**200)):
        p = k*d+1
        h = p+1
        check(gcd(d, p*h) == 1, d, k)
        points = (1, k+1, h-1, h-k-1)
        check(all((g*x+x) % h == 0 for x in points for g in (p, 2*p+1)), d, k)
        labels = [x*d*k // h for x in points]
        check(len(set(labels)) == 4, d, k)
        check([m % k for m in labels] == [0, 0, k-1, k-1], d, k)
        count["four-point precision examples"] += 1


def main() -> None:
    counts = Counter()
    test_ordering(counts)
    test_fibres(counts)
    test_masks(counts)
    test_examples(counts)
    for name in sorted(counts):
        print(name, counts[name])
    print("all finite checks passed")


if __name__ == "__main__":
    main()
