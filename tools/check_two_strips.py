"""Exact finite checks for the two-strip argument. Standard library only."""
from fractions import Fraction
from itertools import combinations
from math import comb, gcd


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def determinant(matrix):
    work = [list(row) for row in matrix]
    previous = 1
    sign = 1
    for i in range(len(work) - 1):
        if not work[i][i]:
            pivot_row = next((j for j in range(i + 1, len(work)) if work[j][i]), None)
            if pivot_row is None:
                return 0
            work[i], work[pivot_row] = work[pivot_row], work[i]
            sign *= -1
        pivot = work[i][i]
        for j in range(i + 1, len(work)):
            for k in range(i + 1, len(work)):
                numerator = pivot * work[j][k] - work[j][i] * work[i][k]
                check(numerator % previous == 0, "fraction-free elimination")
                work[j][k] = numerator // previous
        previous = pivot
    return sign * work[-1][-1]


def minor(rows, columns):
    return determinant([[row[j] for j in columns] for row in rows])


def gram(rows):
    return [[sum(x * y for x, y in zip(a, b)) for b in rows] for a in rows]


def verify_complements(sequence, denominator, coefficients, multiplier):
    # Sequence entries are the numerators before their common division.
    rank = len(coefficients) - 1
    n = len(sequence) - rank + 1
    hankel = [sequence[i:i + n] for i in range(rank)]
    toeplitz = [
        [0] * i + coefficients + [0] * (n - rank - 1 - i)
        for i in range(n - rank)
    ]
    check(all(sum(x*y for x, y in zip(row, other)) == 0
              for row in hankel for other in toeplitz), "orthogonality")
    check(minor(hankel, range(rank)) != 0, "full leading Hankel minor")
    for j, entry in enumerate(sequence):
        check((entry - sequence[0] * multiplier**j) % denominator == 0,
              "geometric sequence modulo one")
    ratio = None
    content = 0
    count = 0
    for selected in combinations(range(n), rank):
        complement = [j for j in range(n) if j not in selected]
        left, right = minor(hankel, selected), minor(toeplitz, complement)
        content = gcd(content, right)
        check(left % denominator**(rank - 1) == 0, "Hankel denominator")
        if right:
            signed = Fraction((-1)**sum(selected) * left, denominator**rank * right)
            if ratio is None:
                ratio = signed
            check(signed == ratio, "complementary minor signs")
        else:
            check(left == 0, "zero complementary minor")
        count += 1
    check(content == 1, "primitive Toeplitz wedge")
    check(abs(ratio) * denominator >= 1, "exterior volume lower bound")
    left_volume = determinant(gram(hankel))
    right_volume = determinant(gram(toeplitz))
    check(left_volume == right_volume * ratio**2 * denominator**(2*rank),
          "Gram volume identity")
    # Both sample recurrences have all roots equal, either -2 or -1/2.
    check(right_volume >= (2**rank)**(2*(n-rank)), "Mahler volume")
    return count


def repeated_roots():
    checked = 0
    for base in (5, 9, 15):
        for rank in (1, 2, 3, 4):
            # C=(2z+1)^rank on the horizontal axis. The primitive vertical
            # polynomial is (z+2)^rank. Compute the vertical moments first
            # by evaluating remainders modulo (z+2)^rank at v=-2-base.
            # Scaling by 2^length clears all horizontal denominators.
            length = 2 * rank + 4
            modulus = base**rank
            v = -2 - base
            u = (1 + v) // 2
            vertical = []
            for j in range(length):
                remainder = sum(
                    comb(j, k) * (-2)**(j-k) * (-base)**k
                    for k in range(min(rank, j + 1))
                )
                vertical.append(2**length * remainder)
            horizontal = [sum(comb(j, k)*vertical[k] for k in range(j+1)) // 2**j
                        for j in range(length)]
            coefficients = [comb(rank, i)*2**(rank-i) for i in range(rank+1)]
            checked += verify_complements(vertical, modulus, coefficients, v)
            checked += verify_complements(horizontal, modulus, coefficients[::-1], u)
    return checked


def tower_orbits():
    cases = 0
    for h in range(3, 35):
        p, q = h - 1, 2*h - 1
        for d in range(2, 185):
            if gcd(d, p*q) != 1:
                continue
            b = d
            while gcd(b, h) > 1:
                b //= gcd(b, h)
            a = d // b
            ell = 1
            while pow(q, 2*ell, b) != 1 % b:
                ell += 1
            step = pow(q, 2*ell, a)
            subgroup = {1 % a}
            item = step
            while item not in subgroup:
                subgroup.add(item)
                item = item * step % a
            expected = {(1 + 4*h*ell*j) % a for j in range(a)}
            check(subgroup == expected, "primary subgroup")
            if 4*h*ell % a == 0:
                check(d // gcd(d, h) <= 4*b*b, "reduced denominator")
            for scalar, exponent in ((1, ell), (b, 1), (2*b, 1), (3*b, 1)):
                if (4*h*exponent*scalar) % a == 0:
                    continue
                index = exponent
                while (4*h*h*index*scalar) % a:
                    index *= h
                delta = pow(q, 2*index, d) - 1
                check((delta*scalar) % d != 0, "nonzero translation")
                check((delta*delta*scalar) % d == 0, "square-zero shift")
            cases += 1
    return cases


def examples():
    checked = 0
    for coefficient in range(2, 23):
        for length in range(1, 10):
            b = coefficient + 1
            d = b**length - 1
            p = d + 1
            q = coefficient * p + 1
            points = {pow(b, j, d) for j in range(length)}
            check(len(points) == length, "period")
            check({p*j % d for j in points} == {q*j % d for j in points} == points,
                  "invariant sample")
            energy = Fraction(sum(min(j, d-j)**2 for j in points), length*d*d)
            expected = Fraction(b**length+1, length*(b*b-1)*(b**length-1))
            check(energy == expected, "example energy")
            checked += 1
    return checked


if __name__ == "__main__":
    print("primary group cases", tower_orbits())
    print("complementary minors with repeated roots", repeated_roots())
    print("exact sharp examples", examples())
