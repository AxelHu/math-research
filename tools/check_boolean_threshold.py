"""Finite verification for the simultaneous time and block limits.

Python 3, standard library only. All assertions use integer or rational
arithmetic. The last displayed comparisons are floating-point diagnostics
of finite Bernoulli mixtures. They do not certify a limiting rate.
"""
from collections import defaultdict
from fractions import Fraction
from math import comb, expm1, fsum, isqrt, log, log1p, pi


def lower_profile(limit):
    """Directed integer recursions for h, in units of 1/scale."""
    scale = 10**180
    values = [(0, 0), (0, 0)]
    squares = values.copy()
    for k in range(2, limit+1):
        source = values if k % 2 else squares
        low = high = 0
        for j in range(1, k):
            left, right = source[j]
            coef = (-1)**j*comb(k, j)
            if coef < 0:
                left, right = right, left
            low += coef*left
            high += coef*right
        if k % 2 == 0:
            rad_min = scale-2*high
            rad_max = scale-2*low
            assert 0 < rad_min <= rad_max
            low = scale + isqrt(scale*rad_min)
            high = scale + isqrt(scale*rad_max)+1
        entry = low//2, (high+1)//2
        if k == 2:
            entry = scale, scale
        a, b = entry
        values.append(entry)
        squares.append((a*a//scale, (b*b+scale-1)//scale))
    return [Fraction(lo, scale) for lo, _ in values]


def projected(counts, block):
    result = defaultdict(int)
    for word, weight in enumerate(counts):
        result[block & word] += weight
    return result


def excesses(counts):
    """The first moment is the same at all coordinates by construction."""
    size = len(counts)
    marginal = sum(counts[1::2])
    assert all(sum(c for w, c in enumerate(counts) if w & bit) == marginal
               for bit in range(1, size) if bit.bit_count() == 1)
    return [0] + [sum(c for w, c in enumerate(counts) if w & mask)-marginal
                  for mask in range(1, size)]


def disjoint(left, right):
    """Directly count ordered pairs of nonempty disjoint projections."""
    return sum(a*b for x, a in left.items() for y, b in right.items()
               if x and y and not x & y)


def step(counts):
    """Enumerate both choices of operation on every ordered pair."""
    updated = [0]*len(counts)
    for x, a in enumerate(counts):
        for y, b in enumerate(counts):
            updated[x | y] += a*b
            updated[x & y] += a*b
    assert sum(updated) == 2 * sum(counts)**2
    return updated


def cyclic_inputs(d, seed):
    """A cyclic law, allowing dependence beyond exchangeability."""
    size = 1 << d
    counts = [1] * size
    for word in range(size):
        value = (seed+word*word+3*word) % 11
        for j in range(d):
            rotated = ((word << j) | (word >> (d-j))) & (size-1)
            counts[rotated] += value
    counts[-1] += sum(counts)
    return counts


def check_subsets():
    profiles = lower_profile(8)
    checked = 0
    strict_pairs = 0
    for d in range(2, 8):
        size = 1 << d
        X = cyclic_inputs(d, 5)
        Y = cyclic_inputs(d, 8)
        # Give Y an independent total denominator to form a subprobability.
        M = sum(Y)+13
        H_Y = excesses(Y)
        for n in range(5):
            N = sum(X)
            H_X = excesses(X)
            assert 2*sum(X[1::2]) >= N
            updated = step(X)
            updated_H = excesses(updated)
            diff = [M*a-N*b for a, b in zip(H_X, H_Y)]
            for A in range(1, size):
                k = A.bit_count()
                assert 0 <= Fraction((n+2)*H_X[A], N) <= profiles[k]
                left, right = projected(X, A), projected(Y, A)
                D_X = disjoint(left, left)
                D_Y = disjoint(right, right)
                assert updated_H[A] == 2*N*H_X[A]-D_X
                assert disjoint(left, right) == sum(
                    weight*(H_Y[A]-H_Y[B]) for B, weight in left.items() if B
                )
                actual = M*M*updated_H[A] - N*N*(2*M*H_Y[A]-D_Y)
                comparison = 2*N*M*diff[A]
                retained = 2*N*M
                for B in left:
                    if B and B != A:
                        coef = M*left[B]+N*right[B]
                        comparison += coef*(diff[B]-diff[A])
                        retained -= coef
                assert retained >= 0 and actual == comparison
                if k == 2:
                    assert D_X == 2*H_X[A]**2
                    strict_pairs += 1
                checked += 1
            X = updated
    print("Exact subset comparisons and one-step identities:", checked)
    print("Exact pair recursions:", strict_pairs)


def gates(atoms, denominator):
    """Count all gate choices, grouping exactly equal parameters."""
    result = defaultdict(int)
    for x, a in atoms.items():
        for y, b in atoms.items():
            result[x*y] += a*b
            result[denominator*(x+y)-x*y] += a*b
    return result, denominator**2


def check_mixture(num, den):
    bias = Fraction(num, den)
    atoms = {num: 1}
    total_tests = 0
    for n in range(5):
        total = sum(atoms.values())
        assert total == 2**(2**n-1)
        assert Fraction(sum(x*w for x, w in atoms.items()), den*total) == bias
        for j in (4, 9, 16, 25):
            a, b = isqrt(j), j*j
            # Threshold b0=1/j, corresponding to t=log(j).
            weighted = sum((den-x)*w for x, w in atoms.items() if x*j >= den)
            U = Fraction(weighted, den*total)

            def L(index):
                missed = sum(w*(den-x)**index for x, w in atoms.items())
                return 1-bias-Fraction(missed, total*den**index)

            assert L(a)-Fraction(2*(a-1), j-1)*L(j) <= U
            assert U*(1-Fraction(j-1, j)**(b-1)) <= L(b)
            total_tests += 1
        if n < 4:
            atoms, den = gates(atoms, den)

    print(f"Exact threshold comparisons, p={bias}: {total_tests}, "
          f"distinct parameters at n=4: {len(atoms)}")
    print("Floating diagnostics for n=4")
    print(" k         H        H*       nonconstant     two-cap profile")
    for k in (16, 256, 65536, 2**26, 2**42):
        low = fsum(w * (1-x/den) * (-expm1((k-1)*log1p(-x/den)))
                   for x, w in atoms.items()) / total
        high = fsum(w * (x/den) * (-expm1((k-1)*log(x/den)))
                    for x, w in atoms.items()) / total
        profile = 3*log(log(k))**2/(4*pi**2)
        estimate = min(profile, float(bias)) + min(profile, float(1-bias))
        print(f"{k:14d} {low:8.5f} {high:8.5f}   {low+high:8.5f}    {estimate:8.5f}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_subsets()
    check_mixture(1, 2)
    check_mixture(1, 4)
