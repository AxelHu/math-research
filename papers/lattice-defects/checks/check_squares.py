#!/usr/bin/env python3
"""Finite arithmetic checks for the free-square estimates. Python 3.10+, no dependencies."""
if not __debug__:
    raise RuntimeError("Run this script without -O to enable the assertions.")

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd, prod

P, QBASE, B = 2, 3, 6
AH = ("110000", "001100", "000011") * 2
AV = ("111000", "000111") * 3


def local_squares(n):
    """Rows from south to north. Direct constraints from the two one-step matrices."""
    def extend(rows):
        if len(rows) == n:
            yield rows
            return

        def grow(row):
            i = len(row)
            if i == n:
                yield from extend(rows + (row,))
                return
            for z in range(B):
                if i and AH[row[-1]][z] != "1":
                    continue
                if rows and AV[rows[-1][i]][z] != "1":
                    continue
                yield from grow(row + (z,))

        yield from grow(())

    yield from extend(())


def word_to_int(word):
    value = 0
    for digit in word:
        value = value * B + digit
    return value


def box(n, s):
    """Integer division formula. Coordinates start at the southwest corner."""
    return tuple(tuple((s // (P**(n-1-i) * QBASE**(n-1-j))) % B
                       for i in range(n)) for j in range(n))


def cross(a, c, p, q):
    return p * (a % q) + c // q, q * (a % p) + c // p


def matrix_checks():
    for n in range(1, 5):
        seen = set()
        diag = [Counter() for _ in range(n)]
        other = [Counter() for _ in range(n)]
        mass, conditional = Counter(), Counter()
        for x in local_squares(n):
            s = word_to_int(x[j][j] for j in range(n))
            assert s not in seen
            seen.add(s)
            assert x == box(n, s)
            assert box(n, B**n-1-s) == tuple(tuple(B-1-z for z in row) for row in x)
            for off in range(n):
                diag[off][tuple(x[j][j+off] for j in range(n-off))] += 1
                other[off][tuple(x[j+off][j] for j in range(n-off))] += 1
            w = 2**sum(row.count(0) for row in x)
            i = (n-1)//2
            mass[x[i][i]] += w
            if n == 3 and x[0][0] == x[2][2] == 0:
                conditional[x[1][1]] += w
        assert len(seen) == B**n
        for counts in (diag, other):
            for j, c in enumerate(counts):
                assert len(c) == B**(n-j) and set(c.values()) == {B**j}
        print(f"matrices N={n}, squares={len(seen)}, fibers={[B**j for j in range(n)]}")
        if n == 2:
            assert sum(mass.values()) == 79 and mass[0] == 34
            print("  SW=0 mass 34/79, one-site target 2/7")
        if n == 3:
            assert [mass[z] for z in range(B)] == [1484, 152, 132, 99, 123, 49]
            assert [conditional[z] for z in range(B)] == [512, 32, 16, 8, 16, 4]
            print(f"  center counts {[mass[z] for z in range(B)]}, total {sum(mass.values())}")
            print(f"  SW=NE=0 center counts {[conditional[z] for z in range(B)]}, "
                  f"total {sum(conditional.values())}")


def arithmetic_checks():
    cases = 0
    for p, q in product(range(2, 11), repeat=2):
        b = p*q
        endpoints = {0, b-1}
        for a in range(b):
            free = 0
            for c in range(b):
                h, v = cross(a, c, p, q)
                assert (h//p, v//q) == (a % q, a % p)
                assert (h % p, v % q) == (c//q, c//p)
                free += c in endpoints and h in endpoints
                if gcd(p, q) == 1:
                    if h == v == 0:
                        assert a == 0
                    if h in endpoints and v in endpoints:
                        assert a in endpoints
                cases += 1
            assert free <= 1
        if gcd(p, q) > 1:
            a = b//gcd(p, q)
            assert 0 < a < b-1 and cross(a, 0, p, q) == (0, 0)
    print(f"edge rules, row bound and propagation, p,q=2..10, checked {cases} pairs")


def endpoint_exponent(s, reflected):
    """Exactly all nontrivial factors for w=(1,t,t²,t²,t²,1)."""
    exponents = (0, 1, 2, 2, 2, 0)
    total = 0
    pa = 1
    while pa <= s:
        den = pa
        while den <= s:
            z = (s//den) % B
            total += exponents[B-1-z if reflected else z]
            den *= QBASE
        pa *= P
    return total


def endpoint_checks():
    t = Q(1, 100)
    tails = 4*(7*t)**6/(1-7*t)
    sums = []
    for reflected in (False, True):
        coeff = Counter(endpoint_exponent(s, reflected) for s in range(B**5))
        assert coeff[0] == 1 and coeff[1] == int(not reflected)
        sums.append(sum(count * t**ex for ex, count in coeff.items()))
        print(f"phase {5*int(reflected)} coefficients through t^5, s<6^5",
              [coeff[i] for i in range(6)])
    lo = sums[0]/(sum(sums)+tails)
    hi = (sums[0]+tails)/(sum(sums)+tails)
    scale = 10**9
    lower, upper = int(lo*scale), int(hi*scale)+1
    assert 2*lower > scale
    print(f"t=1/100, tail per phase <= {tails}")
    print(f"phase 0 mass in [{lower}/{scale}, {upper}/{scale}] by exact fractions")


def phase_grid(n, a, m):
    return tuple(tuple(B*((a*P**i*QBASE**j) % m)//m for i in range(n))
                 for j in range(n))


def six_phase_checks():
    legal = {phase_grid(2, a, 7) for a in range(1, 7)}
    special = ((5, 4), (3, 1))
    assert ((5, 4), (3, 0)) in legal and special not in legal
    assert cross(5, 1, P, QBASE) == (4, 3)
    t = Q(1, 1000)
    bound = 5*t*t + 36*t*t/(1-6*t)
    assert bound < t
    print(f"six phases t={t}, first-order error <= {bound} < {t}")
    for n in range(2, 7):
        constant, first = Counter(), []
        for s in range(B**n):
            x = box(n, s)
            seen = []
            for i, j in product(range(n-1), repeat=2):
                block = (x[j][i:i+2], x[j+1][i:i+2])
                if block not in legal:
                    seen.append((i, j, block))
                    if block != special or len(seen) > 1:
                        break
            if not seen:
                constant[x[-1][-1]] += 1
            elif len(seen) == 1 and seen[0][2] == special:
                first.append((s, seen[0][:2]))
        a = pow(B, 1-n, 7)
        y = phase_grid(n, a, 7)
        sy = word_to_int(y[j][j] for j in range(n))
        assert y[-1][-1] == 0
        assert constant == Counter(range(B))
        assert first == [(sy+1, (n-2, n-2))]
        print(f"six phases N={n}, only t^1 term at s={sy+1}, NE 0 -> 1, "
              f"lower-left of defect {first[0][1]}")


def boundary_checks():
    for n in range(3, 7):
        count = 0
        for s in range(B**n):
            x = box(n, s)
            count += all(z == 0 for row in x[1:-1] for z in row[1:-1])
        assert count == B**2
        print(f"3x3 central zeros N={n}, good squares={count}, expected b^2={B**2}")

    # Simultaneous prefix replacement and suffix perturbation, including endpoints.
    cases = 0
    n, r = 18, 2
    for a in range(14):
        sy = (B**n*a)//13 if a != 13 else B**n-1
        for pref in range(B**r):
            u = pref - sy//(B**(n-r))
            base = sy+u*(B**(n-r))
            for h in (-27, -1, 0, 1, 27):
                if (a == 0 and h < 0) or (a == 13 and h > 0):
                    continue
                assert 0 <= base+h < B**n
                for i, j in product(range(n), repeat=2):
                    den = P**(n-1-i)*QBASE**(n-1-j)
                    num = B*P**i*QBASE**j*(a*B**r+13*u)
                    fixed = (num-int(a == 13))//(13*B**r)
                    assert base//den == fixed
                    if min(i, j) >= r:
                        assert (base//den - sy//den) % B == 0
                    if den > 13*B**r*(abs(h)+2):
                        assert (base+h)//den == base//den
                    cases += 1
    print(f"carry bounds after replacing two prefix digits, checked {cases} cells")


def phase_tables():
    table = {}
    pairs_w, pairs_h = set(), set()
    for a in range(1, 13):
        x = phase_grid(4, a, 13)
        key = (x[1][1:3], x[2][1:3])
        assert key not in table
        table[key] = (a, x)
        pairs_w.add(x[0][:2])
        pairs_h.add((x[0][0], x[1][0]))
    assert len(pairs_w) == len(pairs_h) == 12
    return table


def local_score(x, table):
    """D counts nonphase core windows, e counts factors 1/2."""
    bad, penalty = 0, 0
    for i, j in product(range(len(x)-3), repeat=2):
        key = (x[j+1][i+1:i+3], x[j+2][i+1:i+3])
        if key not in table:
            bad += 1
            continue
        a, y = table[key]
        if (a == 1 and x[j][i] == 1 and
                x[j][i+1] != y[0][1] and x[j+1][i] != y[1][0]):
            penalty += 1
        if (a * B**3 % 13 == 1 and x[j+3][i+3] == 5 and
                x[j+3][i+2] != y[3][2] and x[j+2][i+3] != y[2][3]):
            penalty += 1
    return bad, penalty


def twelve_phase_checks():
    table = phase_tables()
    assert min(n for n in range(1, 13) if pow(B, n, 13) == 1) == 12
    for n in range(4, 8):
        good = {}
        expected = {a: tuple(B*(a*B**j % 13)//13 for j in range(1, n-1))
                    for a in range(1, 13)}
        prefixes = {word[:j] for word in expected.values() for j in range(n-1)}
        for s in range(B**n):
            x = box(n, s)
            bad, penalty = local_score(x, table)
            word = tuple(x[i][i] for i in range(1, n-1))
            d = 0
            while word not in prefixes:
                word = word[:-1]
                d += 1
            assert bad >= d
            if not bad:
                good[s] = penalty
        assert len(good) == 12*B**2
        print(f"twelve phases N={n}, all {B**n} squares by direct scores, "
              f"good={len(good)}, D>=d passed")
    for n in range(4, 16):
        total = Q()
        for a in range(1, 13):
            core = (B**n*a//13) % B**(n-1) // B
            for lo, hi in product(range(B), repeat=2):
                s = lo * B**(n-1) + core*B + hi
                bad, penalty = local_score(box(n, s), table)
                assert not bad
                assert penalty == int(a == 1 and lo == 1) + int(a*B**(n-1) % 13 == 1 and hi == 5)
                total += Q(1, 2**penalty)
        assert total == 426 + Q(int(n % 12 == 1), 4)
        print(f"twelve phases N={n}, exact Z with hard interior={total}")
    t = Q(1, 100000)
    rest = 432*6*t/(1-6*t)
    assert rest < Q(1, 4)
    print(f"positive t={t}, excess <= {rest} < 1/4")


def gradient_checks():
    """The six standard basis vectors check the full linear decomposition."""
    for k in range(B):
        u = [int(i == k) for i in range(B)]
        mean = Q(sum(u[1:5]), 4)
        d = [z-mean for z in u]
        a, b = [0, -d[3], d[2]-d[3]], [0, d[1]+d[3]]
        v = [u[0], mean, mean, mean, mean, u[5]]
        for i in range(B):
            assert u[i]-v[i] == a[i % 3]-a[i//2]+b[i % 2]-b[i//3]
        for x in local_squares(3):
            diff = sum(u[z]-v[z] for row in x for z in row)
            edge = sum(a[row[-1] % 3]-a[row[0]//2] for row in x)
            edge += sum(b[x[-1][i] % 2]-b[x[0][i]//3] for i in range(3))
            assert diff == edge
    print("two gradient terms, all six basis vectors, all 216 order-three boxes")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all assertions are active.")
    matrix_checks()
    arithmetic_checks()
    endpoint_checks()
    six_phase_checks()
    boundary_checks()
    twelve_phase_checks()
    gradient_checks()
    print("PASS")
