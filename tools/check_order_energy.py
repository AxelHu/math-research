"""Exact checks for the finite steps of the single-multiplier order bound.

No third-party packages. Run with Python 3.10+ and optionally -O.
The logarithmic choice of the prime and the asymptotic constants are proved
on paper. This file independently checks the integer data used there.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, prod
from typing import Iterable


def check(value: bool, *context: object) -> None:
    if not value:
        raise ArithmeticError(context)


@lru_cache(maxsize=None)
def factors(value: int) -> dict[int, int]:
    result = {}
    prime = 2
    while prime * prime <= value:
        while value % prime == 0:
            result[prime] = result.get(prime, 0) + 1
            value //= prime
        prime += 1
    if value > 1:
        result[value] = 1
    return result


@lru_cache(maxsize=None)
def orbit(multiplier: int, modulus: int) -> tuple[int, ...]:
    values = [1]
    while (next_value := values[-1] * multiplier % modulus) != 1:
        check(len(values) < modulus, multiplier, modulus, values)
        values.append(next_value)
    return tuple(values)


def distance_num(value: int, modulus: int) -> int:
    residue = value % modulus
    return min(residue, modulus - residue)


def square_sum(values: Iterable[int], modulus: int) -> int:
    return sum(distance_num(value, modulus) ** 2 for value in values)


def check_masks(modulus: int, multiplier: int, counts: Counter) -> None:
    values = orbit(multiplier, modulus)
    order = len(values)
    if order == 1:
        return
    counts["cyclic arrays"] += 1
    prime_orders = {p: len(orbit(multiplier % p, p)) for p in factors(modulus)}
    used = {p: 1 for p in prime_orders}
    for ell, exponent in factors(order).items():
        component = ell**exponent
        u = pow(multiplier, order // ell, modulus)
        active = {p for p in prime_orders if prime_orders[p] % component == 0}
        target = prod(p**factors(modulus)[p] for p in active)
        check(target == modulus // gcd(modulus, (u - 1) ** 2), modulus, multiplier, ell)
        counts["prime masks"] += 1
        if target != modulus // gcd(modulus, u - 1):
            counts["second difference needed"] += 1
        if target == 1:
            check((u - 1) % modulus != 0, modulus, multiplier, u)
            check((u - 1) ** 2 % modulus == 0, modulus, multiplier, u)
            counts["translation exits"] += 1
        else:
            reduced_order = len(orbit(multiplier % target, target))
            check(reduced_order % component == 0, target, multiplier, ell)
            for p in active:
                used[p] *= component
                check(prime_orders[p] > 1 and reduced_order % prime_orders[p] == 0, p)
            if target < modulus:
                counts["proper nonempty supports"] += 1
        if modulus > 64 and (ell > 11 or order > 90):
            continue
        differences = [pow(u, j, modulus) - 1 for j in range(1, ell)]
        twice = [a * b % modulus for a, b in product(differences, repeat=2)]
        check(all(modulus // gcd(modulus, value) == target for value in twice),
              modulus, multiplier, ell)
        base_energy = square_sum(values, modulus)
        cost = sum(square_sum((value * f for value in values), modulus) for f in twice)
        check(cost <= 4 * ell**2 * base_energy, modulus, multiplier, ell, cost)
        counts["ordered pairs of differences"] += len(twice)
    for p, part in used.items():
        check(prime_orders[p] % part == 0, modulus, multiplier, p, part)


def collision(weights: Counter, modulus: int) -> Fraction:
    projected = Counter()
    for value, weight in weights.items():
        projected[value % modulus] += weight
    return Fraction(sum(w * w for w in projected.values()), sum(weights.values()) ** 2)


def symmetrize(weights: Counter) -> Counter:
    reflected = Counter()
    for value, weight in weights.items():
        reflected[value] += weight
        reflected[-value] += weight
    return reflected


def check_ratio(modulus: int, multiplier: int, counts: Counter) -> None:
    values = orbit(multiplier, modulus)
    width = min(len(orbit(multiplier % p, p)) for p in factors(modulus))
    if width < 3:
        return
    sample = set(values[:min(8, width)])
    size = len(sample)
    check(all(gcd(x-y, modulus) == 1 for x, y in product(sample, repeat=2) if x != y))
    # Symmetric integer weights, some inputs repeated modulo the denominator.
    weights = symmetrize(Counter({0: 2, 1: 5, 4: 2, modulus + 1: 1}))
    costs = [square_sum((a * x for x in values), modulus) for a in range(modulus)]
    mean = Fraction(sum(w * costs[a % modulus] for a, w in weights.items()), sum(weights.values()))
    retained = Counter({a: w for a, w in weights.items() if costs[a % modulus] <= 2*mean})
    check(sum(retained.values()) * 2 >= sum(weights.values()))
    check(collision(retained, modulus) <= 4 * collision(weights, modulus))
    ratios = {}
    for a, b, s, t in product(retained, retained, sample, sample):
        if s != t:
            ratios[(a-b)*pow(s-t, -1, modulus) % modulus] = (a, b, s, t)
    total = 0
    best = None
    for xi in range(modulus):
        trial = Counter()
        for a, w in retained.items():
            for b in sample:
                trial[(a+xi*b) % modulus] += w
        prob = collision(trial, modulus)
        total += prob
        if best is None or prob < best[0]:
            best = prob, xi
    check(total == modulus * collision(retained, modulus) / size + Fraction(size-1, size))
    if len(ratios) == modulus:
        _, xi = best
        delta = 0
        counts["full ratio sets"] += 1
    else:
        xi = next(t for t in range(modulus) if t not in ratios)
        delta = 1
        counts["incomplete ratio sets"] += 1
    a, b, s, t = ratios[xi-delta]
    new = Counter()
    separated = 0
    for value, weight in retained.items():
        for sign in sample:
            left = (s-t)*value
            right = (a-b+delta*(s-t))*sign
            new[left+right] += weight
            separated += weight * (costs[left % modulus] + costs[right % modulus])
    measured = sum(w * costs[x % modulus] for x, w in new.items())
    check(measured <= separated, modulus, multiplier)
    check(collision(symmetrize(new), modulus) <= collision(retained, modulus)/size + Fraction(1,modulus))
    if delta == 1:
        check(collision(new, modulus) == collision(retained, modulus) / size)


def main() -> None:
    counts = Counter()
    for modulus in range(3, 201):
        for multiplier in range(2, modulus):
            if gcd(multiplier, modulus) != 1:
                continue
            if modulus % 2 == 1 or multiplier % 4 == 1:
                check_masks(modulus, multiplier, counts)
            if modulus <= 47 and multiplier < 8:
                check_ratio(modulus, multiplier, counts)
    for modulus, multiplier in [(1009, 2), (1009, 3), (1013, 5), (7*13*19, 2), (29*37, 2)]:
        check_masks(modulus, multiplier, counts)
        check_ratio(modulus, multiplier, counts)
    for label in ("full ratio sets", "incomplete ratio sets", "translation exits",
                  "proper nonempty supports", "second difference needed"):
        check(counts[label] > 0, label)
    for label in sorted(counts):
        print(label, counts[label])
    print("all finite checks passed")


if __name__ == "__main__":
    main()
