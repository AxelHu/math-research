#!/usr/bin/env python3
"""Exact finite cross-checks for marked secants and the omitted-sheet norm.

Run from the repository root with python3 -B tools/check_marked_secants.py.
These checks do not compute divisors on a curve or assume that a projection
has degree one. They use the Python standard library and require assertions.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, factorial, gcd


def binomial(n, k):
    """Coefficient of z**k in (1+z)**n, for integral n."""
    if k < 0:
        return 0
    if n < 0:
        return (-1)**k * comb(k-n-1, k)
    return comb(n, k)


def secant_coefficient(G, a):
    """[z**(a+1)] (1+2z)**G (1+z)**(a-G-1)."""
    return sum(2**i * comb(G, i) * binomial(a-G-1, a+1-i)
               for i in range(a+2))


def pushforward(G, a):
    """Expand every power of theta before integrating the X_a factor."""
    x_coeff = theta_coeff = 0
    for i in range(a+1):
        multiplier = binomial(a-2-i, a-i)
        x_coeff += (a-1-i) * multiplier * comb(G, i)
        theta_coeff += multiplier * (comb(G, i)-binomial(G-1, i-1))
    return x_coeff, theta_coeff


def ordered_sign(word):
    """Exterior sign for a word in degree-one generators."""
    if len(set(word)) != len(word):
        return 0
    inversions = sum(x > y for i, x in enumerate(word) for y in word[i+1:])
    return (-1)**inversions


def mixed_integral(G, i):
    """Contract ell^2 theta_E^(i-1) / (2 (i-1)!) in a symplectic basis.

    D letters are 0,...,2G-1. E letters start at 2G. Integral E words
    must be unions of distinct pairs, with the orientation (u,v).
    """
    pairs = [(2*G+2*r, 2*G+2*r+1) for r in range(G)]
    terms = []
    for r, (u, v) in enumerate(pairs):
        terms.append((1, (2*r, v)))
        terms.append((-1, (2*r+1, u)))
    result = Counter()
    for choice in combinations(pairs, i-1):
        tail = tuple(x for pair in choice for x in pair)
        for s, first in terms:
            for t, second in terms:
                word = first + second + tail
                e_letters = {x for x in word if x >= 2*G}
                if len(e_letters) != 2*i or any(x ^ 1 not in e_letters for x in e_letters):
                    continue
                d_pair = tuple(sorted((first[0], second[0])))
                result[d_pair] += s*t*ordered_sign(word)
    return {k: v for k, v in result.items() if v}


def check_mixed_terms():
    for G in range(1, 9):
        for i in range(1, G+1):
            expected = {(2*r, 2*r+1): -2*comb(G-1, i-1) for r in range(G)}
            assert mixed_integral(G, i) == expected
    print('exterior mixed signs checked for 1 <= i <= G <= 8')


def check_classes(G, a):
    q = G-2*a
    M = q-1
    c = comb(G, a)
    alpha = comb(G-1, a)-comb(G-1, a-1)
    x, theta = pushforward(G, a)
    assert (x, theta) == (-c, alpha)
    assert G*theta == q*c
    count = secant_coefficient(G, a)
    assert count == comb(G, a+1)-c > 0
    assert (a+1)*count == G*theta+x == M*c
    # A common divisor of the two coefficients is the only assumed
    # restriction on the generic degree here.
    max_degree = gcd(c, alpha)
    mark_multiple = M*G//gcd(G, 2*a)
    assert M*c//max_degree == mark_multiple
    return count, M*c, max_degree, mark_multiple


def check_dimensions(G, a):
    N, M, rho = G-a, G-2*a-1, G-2*a-2
    assert G >= 4*a+7 and rho > 2*a+4
    for n in range(1, N+1):
        regular = 2*n-G-1
        assert regular <= (M if n == N else n-a-2)
        # When h^1(B^2) >= 2 the integer Clifford bound is h^0 <= n-a.
        assert (2*n-(2*a+1)+2)//2 == n-a
        assert 2*(n-a)-2*n+G-5 <= rho-2
        # When h^1(B^2) = 1 a singular pencil has two dimension bounds.
        assert min(2*n-G-1, 2*G-2-2*n) <= rho-2
        if n <= N-2:
            assert 2*n-G <= n-a-2
        else:
            assert 2*G-2-2*n+1 <= n-a-2
            if n == N-1:
                assert 2*n-G-1 <= n-a-2
    assert 2*gcd(G, 2*a) < N-1
    assert (G-2*a)*a-(N-1) == (a-1)*M


def check_orderings(N):
    """Fix an omitted sheet zero and count the fibers of the other sheets.

    The labels 0 and 1 refer to the two colliding values on a simple
    branch fiber. The collision is unordered, so keep one of two orders.
    """
    ordinary = Counter()
    branch = Counter()
    for perm in permutations(range(N)):
        for k in range(1, N):
            ordinary[perm[0], k, perm[k]] += 1
        i, j = perm.index(0), perm.index(1)
        if 0 < i < j:
            branch[perm[0], i, j] += 1

    for image in range(N):
        for k in range(1, N):
            for other in range(N):
                expected = 0 if image == other else factorial(N-2)
                assert ordinary[image, k, other] == expected
        for k, l in combinations(range(1, N), 2):
            expected = factorial(N-3) if image >= 2 else 0
            assert branch[image, k, l] == expected
    for size in range(2, N):
        # Compare the count on one selected set with the total over
        # ramification values in the unweighted diagonal formula.
        collisions = sum(value for (_, i, j), value in branch.items() if j <= size)
        assert 2*collisions == factorial(N-2)*size*(size-1)
    print('ordinary and simple-branch orderings', N, factorial(N))


def check_degree(G, a, j, b, m):
    N = G-a
    R = 2*G-2+2*N
    assert 2 <= j <= G-2*a and b >= 1
    excess = m*(N-1)-b*R*(j-1)
    lam = b*(j-1)*(R-4)-m*(N-2)
    # Sum the integral norms and compare degrees after removing j(N-3)!.
    norm_degree = (N-2)*m - 2*b*(j-1)*(2*G-2) + lam*N
    assert norm_degree == -(N-2)*excess
    assert (N-1)*lam == 2*b*(j-1)*(a+1)-(N-2)*excess
    if excess == 0:
        assert lam > 0
    q = G-2*a
    if j == q:
        t = Fraction(G*a, N-1)
        assert G+q-1 - Fraction(R*(q-1), 2*(N-1)) == t
        assert Fraction(q, G)*t-1 == Fraction((a-1)*(q-1), N-1)
        if b == 1 and excess <= 0:
            assert (m-2*(q-1))*gcd(G, 2*a) < (q-1)*G
    return excess, lam


def check_thresholds():
    tested = equalities = 0
    for a in range(1, 33):
        for G in range(4*a+7, 4*a+80):
            check_dimensions(G, a)
            check_classes(G, a)
            N = G-a
            R = 2*G-2+2*N
            for j in sorted({2, G-2*a-1, G-2*a}):
                for b in (1, 2, 3, G-2):
                    floor = b*R*(j-1)//(N-1)
                    for m in (floor-1, floor, floor+1):
                        excess, _ = check_degree(G, a, j, b, m)
                        assert (excess <= 0) == (m <= floor)
                        tested += 1
                        equalities += int(excess == 0)
    assert check_degree(45, 4, 37, 1, 153) == (0, 9)
    assert check_classes(45, 2) == (13200, 39600, 22, 1800)
    for G in range(11, 180):
        q = G-2
        # At a = 1, the class of Z is (G-2)theta - Gx.
        for k in (1, 2, 3, 4):
            if k*(G-2) % 2:
                continue
            b = k*(G-2)//2
            m = 2*b*(G+q-1)-k*G
            assert check_degree(G, 1, q, b, m)[0] == 0
    print('threshold tests', tested, 'including equality', equalities)
    print('endpoint G=45 a=4 j=37 m=153 b=1 lambda=9')
    print('G=45 a=2 count=13200 marked=39600 degree_divides=22 mark_multiple=1800')


def check_planes():
    for e in range(9, 4000, 2):
        G = (e-1)*(e-2)//2
        a = (e+1)//6
        N = G-a
        m = e*(2*e-7)
        j = G-(e+1)//3
        assert G >= 4*a+7 and e-4 >= 2*a+1
        assert m == 4*G-4-e
        residual = -check_degree(G, a, j, 1, m)[0]
        if e == 6*a+3:
            assert j == G-2*a-1
            assert residual == 16*a*a+4*a-2
        else:
            assert e in (6*a-1, 6*a+1) and a >= 2
            assert j == G-2*a
            assert residual == (e-6*a+2)*(N-1)-2*a*(a+1)
            if e == 6*a-1:
                assert residual == 2*(8*a-1)*(a-1)
        assert residual > 0
        if e <= 17:
            print('plane', e, 'genus', G, 'degree', m, 'vanishing from', j,
                  'strict margin', residual)
    print('plane tests all odd degrees from 9 through 3999')


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check_mixed_terms()
    for N in range(4, 9):
        check_orderings(N)
    check_thresholds()
    check_planes()
    print('MARKED_SECANTS_PASS')


if __name__ == '__main__':
    main()
