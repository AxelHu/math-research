"""Exact coefficient, restriction and complex checks for preprint #182.

Run with Python 3.10 or newer.  All arithmetic uses integers.  The modular
rank is computed separately by check_nonic_rank.cpp. Geometric vanishing
and the comparison with the Jacobian scheme are proved in the paper.
"""

from collections import defaultdict
from itertools import combinations, combinations_with_replacement
from math import comb


def choose(n: int, k: int) -> int:
    """The coefficient of z**k in (1+z)**n, including negative n."""
    if k < 0:
        return 0
    if n < 0:
        return (-1) ** k * comb(k - n - 1, k)
    return comb(n, k)


def chi(genus: int, q: int, p: int) -> int:
    return sum(
        2**i * comb(genus, i) * choose(p + q - genus, q - i)
        for i in range(min(genus, q) + 1)
    )


def alternate_chi(genus: int, q: int, p: int) -> int:
    return sum(
        comb(genus, i) * choose(p + q - i, q - i)
        for i in range(min(genus, q) + 1)
    )


def check_euler() -> None:
    tested = reflected = 0
    for genus in range(1, 36):
        for q in range(genus + 4):
            for p in range(-8, 9):
                val = chi(genus, q, p)
                assert val == alternate_chi(genus, q, p)
                if q:
                    assert val - chi(genus, q, p - 1) == chi(genus, q - 1, p)
                if p == -1:
                    assert val == comb(genus, q)
                tested += 1
                if p >= 0:
                    continue
                shift = -p - 1
                t = genus - q + shift
                if t < 0:
                    assert val == 0
                    continue
                assert genus - t + shift == q
                assert val == (-1) ** shift * chi(genus, t, p)
                if q <= genus:
                    # Terms of the resolution by restrictions to distinct points.
                    alternating = sum(
                        (-1) ** h * comb(shift, h) * comb(genus, t - h)
                        for h in range(shift + 1)
                    )
                    assert alternating == chi(genus, t, p)
                reflected += 1
    print(f"Euler and restriction identities: {tested}; reflected pairs: {reflected}")


def inversion_sign(left: tuple[int, ...], right: tuple[int, ...]) -> int:
    return (-1) ** sum(i > j for i in left for j in right)


def complement(indices: tuple[int, ...], f: int) -> tuple[int, ...]:
    return tuple(i for i in range(f) if i not in indices)


def symmetric_step(word: tuple[int, ...], kept: tuple[int, ...], f: int) -> dict:
    """Symmetric/exterior differential. Each entry rho[row,col] is formal."""
    result = defaultdict(int)
    for pos, col in enumerate(word):
        rest = word[:pos] + word[pos + 1 :]
        for row in range(f):
            if row in kept:
                continue
            wedge = tuple(sorted((*kept, row)))
            sign = inversion_sign((row,), kept)
            result[rest, wedge, (row, col)] += sign
    return dict(result)


def koszul_step(word: tuple[int, ...], kept: tuple[int, ...], f: int) -> dict:
    """Top direct-image row of the Koszul resolution, in complementary bases.

    The factor from contraction of a symmetric monomial is its multiplicity.
    The exterior factor uses contraction on wedge^(f-k) F^vee before applying
    the complement isomorphism with wedge^k F.
    """
    omitted = complement(kept, f)
    result = {}
    for pos, row in enumerate(omitted):
        remaining = omitted[:pos] + omitted[pos + 1 :]
        wedge = complement(remaining, f)
        sign = inversion_sign(omitted, kept) * (-1) ** pos
        sign *= inversion_sign(remaining, wedge)
        for col in set(word):
            rest = list(word)
            rest.remove(col)
            result[tuple(rest), wedge, (row, col)] = sign * word.count(col)
    return result


def check_complexes() -> None:
    vectors = arrows = 0
    for a in range(2, 5):
        for q in range(1, 5):
            for f in range(q, q + a):
                c = f - a + 1
                p = f - a - q
                assert p <= -1
                for k in range(q + 1):
                    i = f - k
                    assert p - i == -a - (q - k)
                    assert a - 1 - i == k - c
                    for word in combinations_with_replacement(range(a), q - k):
                        for kept in combinations(range(f), k):
                            d = symmetric_step(word, kept, f)
                            other = koszul_step(word, kept, f)
                            if i:
                                sign = (-1) ** (i - 1)
                                assert other == {b: sign * x for b, x in d.items()}
                            else:
                                assert not d and not other
                            vectors += 1
                            arrows += len(d)
                            # Collect coefficients of the formal quadratic
                            # monomials in the entries of an arbitrary matrix.
                            square = defaultdict(int)
                            for (v, w, e1), x in d.items():
                                for (v2, w2, e2), y in symmetric_step(v, w, f).items():
                                    key = v2, w2, tuple(sorted((e1, e2)))
                                    square[key] += x * y
                            assert not any(square.values())
    print(f"Two complexes: {vectors} basis vectors, {arrows} symbolic terms")


def check_plane() -> None:
    for d in range(1, 1001):
        e = 2 * d + 7
        genus = (e - 1) * (e - 2) // 2
        b = e * (2 * d + 3)
        q = (b + 3) // 2
        j = genus - q
        t = genus + q - 1 - b
        assert b - 2 * q == -3
        assert (2 * d + e + 2) * (2 * d + e + 4) // 8 == q
        assert j == (e - 1) // 2 and t == j + 2
        assert 3 * (e - 3) - (2 * d + e) == e - 2
        assert q <= genus - (e + 3) // 4 - 1
    print("First-boundary indices and twists: 1000 plane examples")

    g, b = 28, 45
    layers = [chi(g, q, b - 2 * q) for q in range(24)]
    assert layers[19:] == [843608752164, 250500612663, 40667976672, 2415947382, 98280]
    assert sum(layers) == 15771484507250
    assert chi(g, 24, -3) == chi(g, 6, -3) == 200655
    assert 2 * comb(g, 5) == 196560
    assert comb(g, 4) == 20475
    print("Nonic dimensions through degree 23:", layers)
    print("Nonic length through degree 23:", sum(layers))
    print("Residual map dimensions:", 2 * comb(g, 5), "to", comb(g, 4))


def section_label(section: tuple[int, int, int]) -> int:
    """Polynomial weight of a basis element, also used to label its coordinate."""
    x, y, z = section
    assert x + y + z == 7
    return (x + 9 * y) % 63


def monomial_profile(labels: list[int], degree: int) -> list[int]:
    """Count monomials by weight using the generating series of a polynomial ring."""
    counts = [[0] * 63 for _ in range(degree + 1)]
    counts[0][0] = 1
    for label in labels:
        for d in range(1, degree + 1):
            for w, value in enumerate(counts[d - 1]):
                counts[d][(w + label) % 63] += value
    return counts[degree]


def check_nonic_presentation() -> None:
    """Check the bases, weight partitions and integer implications of the rank test.

    The augmented rank below is an input from check_nonic_rank.cpp.
    This Python check does not perform modular row reduction.
    """
    assert all(1009 % d for d in range(2, 32))
    assert 61 - 54 - 2 * 4 == 63 - 54 - 2 * 5 == -1
    quartic_dim = chi(28, 4, -1)
    quintic_dim = chi(28, 5, -1)
    ordinary = [
        (i, j, 7 - i - j)
        for i in range(8)
        for j in range(8 - i)
        if j < 7 and 7 - i - j < 7
    ]
    marked = ordinary + [(0, 0, 7), (8, -1, 0)]
    assert len(ordinary) == 61 - 28 + 1 == 34
    assert len(marked) == 63 - 28 + 1 == 36
    # At P and Q' the orders of x, y and z are respectively
    # (1,9,0) and (1,0,9) in frames z^7 and y^7.
    assert [(i + 9 * j, i + 9 * k) for i, j, k in marked[-2:]] == [(0, 63), (-1, 8)]
    assert all(i + 9 * j >= 1 and i + 9 * k >= 1 for i, j, k in ordinary)
    for i, j, k in ordinary:
        assert (i, k, j) in ordinary
        assert (section_label((i, k, j)) + 8 * section_label((i, j, k))) % 63 == 0

    # Reduce octic products by x^9 = -y^8 z - y z^8. Check homogeneity
    # and count the coefficient quadrics before adjoining cubic factors.
    remainders = set()
    for left, right in combinations_with_replacement(marked, 2):
        i, j, k = (a + b for a, b in zip(left, right))
        j += 2
        reduced = [(i, j, k)] if i < 9 else [
            (i - 9, j + 8, k + 1), (i - 9, j + 1, k + 8)
        ]
        for x, y, z in reduced:
            assert min(x, y, z) >= 0 and x < 9 and x + y + z == 16
            label = section_label(left) + section_label(right)
            assert (x + 9 * (y - 2) - label) % 63 == 0
            remainders.add((x, y, z))
    assert len(remainders) == 99

    labels = [section_label(s) for s in marked]
    quartics = monomial_profile(labels[:-2], 4)
    quintics = monomial_profile(labels, 5)
    arrows = [((w - 1) % 63, (-8 * w - 1) % 63) for w in range(63)]
    assert all(sorted(coords) == list(range(63)) for coords in zip(*arrows))
    assert sum(quartics) == comb(37, 4) == 66045
    assert sum(quintics) == comb(40, 5) == 658008
    assert sum(quintics[u] + quintics[v] for u, v in arrows) == 2 * sum(quintics)
    assert arrows[28] == (27, 27)
    assert quartics[28] == 1027 and quintics[27] == 10484

    baseline = 2 * (sum(quintics) - quintic_dim)
    assert baseline == 1119456
    augmented_from_cpp = 1139930
    rank_lower_bound = augmented_from_cpp - baseline
    assert rank_lower_bound == 20474
    upper_bound = quartic_dim - rank_lower_bound
    assert upper_bound == 1
    length = sum(chi(28, q, 45 - 2 * q) for q in range(24)) + upper_bound
    assert length == 15771484507251
    print("Nonic matrix size:", len(remainders) * 2 * comb(38, 3) + sum(quartics),
          "rows,", 2 * sum(quintics), "columns in 63 blocks")
    print("Using the augmented rank from the C++ verifier:", augmented_from_cpp)
    print("Upper bound on H_24:", upper_bound)
    print("Nonic length using the matching geometric lower bound:", length)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_euler()
    check_complexes()
    check_plane()
    check_nonic_presentation()
