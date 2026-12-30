"""Independent finite checks for Ordered cancellation and phase correlations.

Run with Python 3.10 or later. Only the standard library is needed. No check
uses group or polynomial software. The finite computations are illustrative.
"""

from collections import Counter
from itertools import permutations, product
from math import comb, gcd
from pathlib import Path


POSITIVE = ("000", "100", "200")
NEGATIVE = ("010", "001", "022")
ADDED = "012"
LIFT = ("000", "010", "100", ADDED, "200", "022", ADDED, "001")
FORMS = tuple(permutations(range(3), 2))


def column(rows, form):
    a, b = form
    letters = []
    for row in rows:
        x, y, z = map(int, row)
        letters.append((x + a * y + b * z) % 3)
    return tuple(letters)


def trace(word, signs):
    """Return stack heights and opening positions, or None if not trivial."""
    stack = []
    heights = []
    opening = list(range(len(word)))
    for i, letter in enumerate(word):
        if stack and word[stack[-1]] == letter and signs[stack[-1]] == -signs[i]:
            opening[i] = stack.pop()
        else:
            stack.append(i)
        heights.append(len(stack))
    if stack:
        return None
    return tuple(heights), tuple(opening)


def first_example():
    original = POSITIVE + NEGATIVE
    columns = [column(original, form) for form in FORMS]
    assert len(set(columns)) == 6
    for word in columns:
        assert word[:3] == (0, 1, 2)
        assert sorted(word[3:]) == [0, 1, 2]

    failures = 0
    for order in permutations(range(6)):
        signs = tuple(1 if i < 3 else -1 for i in order)
        if any(trace(tuple(w[i] for i in order), signs) is None for w in columns):
            failures += 1
    assert failures == 720

    assert Counter(LIFT[::2]) == Counter(POSITIVE + (ADDED,))
    assert Counter(LIFT[1::2]) == Counter(NEGATIVE + (ADDED,))
    lifted = [column(LIFT, form) for form in FORMS]
    signs = (1, -1) * 4
    manuscript = (Path(__file__).resolve().parents[1] / "paper.tex").read_text(
        encoding="utf-8"
    )
    for word in lifted:
        assert trace(word, signs) is not None
        assert "".join(map(str, word)) in manuscript
    exponents = [int(row[0]) for row in LIFT]
    assert sum(a * b for a, b in zip(signs, exponents)) == 3
    assert sum(sign for sign, row in zip(signs, LIFT) if row == "100") == 1
    assert 27 * sum(n * n for n in Counter(LIFT).values()) == 270
    print("Six-row example: all 720 orderings fail. The eight-row lift works.")
    print("Signed exponent = 3. Binary failure lower bound = 1/270.")
    return lifted, signs, exponents


def gluing(words, signs, exponents):
    """Track every copy of each player's word, retaining the given witness."""
    expected = sum(a * b for a, b in zip(signs, exponents))
    previous = None
    steps = 0
    while words:
        paths = [trace(word, signs) for word in words]
        assert all(path is not None for path in paths)
        highest, opening = max(paths)
        assert previous is None or highest < previous
        previous = highest
        remaining = []
        for word, (heights, partner) in zip(words, paths):
            if heights == highest:
                assert partner == opening
                assert all(word[i] == word[j] for i, j in enumerate(opening))
            else:
                remaining.append(word)
                remaining.append(tuple(word[j] for j in opening))
        words = remaining
        exponents = [a - exponents[j] for a, j in zip(exponents, opening)]
        assert sum(a * b for a, b in zip(signs, exponents)) == expected
        steps += 1
    assert len(set(exponents)) > 1
    assert steps == 12
    assert steps <= comb(8, 4) - comb(8, 3)
    print(f"Gluing: {steps} steps, each preserving the signed exponent.")


def carry_arrays():
    cases = 0
    for p in (2, 3, 5, 7, 11, 13):
        for i in range(1, p):
            values = [comb(s, i) for s in range(p)]
            for j in range(1, 10 * p + 1):
                values = [values[(s + 1) % p] - values[s] for s in range(p)]
                valuation = max(0, (j - i + p - 2) // (p - 1))
                assert all(x % (p ** valuation) == 0 for x in values)
                cases += 1
    print(f"Periodic binomial differences: {cases} complete arrays checked.")


def multiply(p, *words):
    """Normal form in C_p * C_p. Each syllable is a pair (factor, power)."""
    reduced = []
    for word in words:
        for factor, power in word:
            if reduced and reduced[-1][0] == factor:
                power += reduced.pop()[1]
            if power % p:
                reduced.append((factor, power % p))
    return tuple(reduced)


def inverse(word):
    return tuple((factor, -power) for factor, power in reversed(word))


def free_product(p):
    def a_power(t):
        return (("a", t),)

    def u(s):
        return multiply(p, (("b", s),), a_power(-s))

    for t, s in product(range(p), repeat=2):
        assert multiply(p, a_power(t), u(s), a_power(-t)) == multiply(
            p, inverse(u(t)), u(t + s)
        )

    coefficients = []
    for i in range(1, p):
        prefix = ()
        for j, c in enumerate(coefficients, start=1):
            prefix = multiply(p, prefix, c * comb(i, j))
        next_coefficient = multiply(p, inverse(prefix), u(i))
        assert multiply(p, prefix, next_coefficient) == u(i)
        assert sum(power for _, power in next_coefficient) % p == 0
        coefficients.append(next_coefficient)

    c = u(1)
    for _ in range(2, 8):
        c = multiply(p, a_power(1), c, a_power(-1), inverse(c))
        conjugates = (
            multiply(p, a_power(t), c, a_power(-t))
            for t in reversed(range(p))
        )
        assert multiply(p, *conjugates) == ()


def carry_games():
    games = 0
    for p in (2, 3, 5, 7):
        for t in (2, 3, 4, 5, 7, 10):
            # Phases are integer exponents mod p*t. The final branch wraps.
            factors = [1] * (t - 1) + [1 - t]
            for x, y in product(range(p), repeat=2):
                z = (x + y) % p
                carry = (x + y - z) // p
                for branch in factors:
                    exponent = branch * (x + y - z)
                    assert (exponent - p * carry) % (p * t) == 0
                for shift in (x, y, -z):
                    assert sum(shift * f for f in factors) % (p * t) == 0
                if gcd(p, t) == 1:
                    assert (pow(p, -1, t) * (x + y - z) - carry) % t == 0
            if gcd(p, t) != 1:
                assert all((p * u - 1) % t != 0 for u in range(t))
                assert sum((x + 1) // p for x in range(p)) == 1
            games += 1
    print(f"Cyclic-output GHZ carry games: {games} instances checked.")


def coprime_binary_fibres():
    questions = [(x, y, (x + y) % 3) for x, y in product(range(3), repeat=2)]
    classical = set()
    for labels in product(range(2), repeat=9):
        target = tuple(
            sum(labels[3 * j + q[j]] for j in range(3)) % 2 for q in questions
        )
        classical.add(target)
    recovered = set()
    for target in product(range(2), repeat=9):
        parity = {}
        for j, s in product(range(3), repeat=2):
            parity[j, s] = sum(
                bit for q, bit in zip(questions, target) if q[j] == s
            ) % 2
        residues = {
            (bit - sum(parity[j, q[j]] for j in range(3))) % 2
            for q, bit in zip(questions, target)
        }
        if len(residues) == 1:
            recovered.add(target)
    assert recovered == classical and len(recovered) == 128
    print("All 512 binary targets on (x,y,x+y) over F_3: 128 are classical.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    gluing(*first_example())
    carry_arrays()
    for prime in (2, 3, 5, 7):
        free_product(prime)
    print("Free product identities checked at p = 2, 3, 5, 7.")
    carry_games()
    coprime_binary_fibres()
