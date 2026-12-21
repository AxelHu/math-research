"""Finite integer and rational checks for Typical and prescribed fibres.

Run with Python 3 and assertions enabled. The tests cover cylinder
combinatorics and constants. They make no inference about Fourier decay
or the behaviour of an arbitrary limiting disintegration.
"""
from collections import Counter
from fractions import Fraction
from itertools import product


def check_polynomial():
    # The two-map set on [0,1]. At level n both endpoints have denominator 5^n.
    assert 2**4 > Fraction(5, 2)**3
    intervals = [(0, 1)]
    den = 1
    count = 0
    for n in range(1, 8):
        den *= 5
        intervals = [
            (5*lo + offset*(hi-lo), 5*lo + (offset+2)*(hi-lo))
            for lo, hi in intervals for offset in (0, 3)
        ]
        # Numerators of u+u^2 have denominator den^2.
        ranges = [(lo*(den+lo), hi*(den+hi)) for lo, hi in intervals]
        for i, (a, b) in enumerate(ranges):
            for j, (c, d) in enumerate(ranges):
                assert (a-d <= 0 <= b-c) == (i == j)
                assert (b-c == 2*den**2) == (i == 2**n-1 and j == 0)
                count += 1
        # The two extreme values of z-(y+y^2) for 0 <= z <= 3.
        assert -ranges[-1][1] == -2*den**2
        assert 3*den**2 - ranges[0][0] == 3*den**2
    print("Polynomial example, cylinder pairs through depth 7:", count)


def check_scales():
    # T=k^2 and |zeta|=RT. Choose n exactly as in the frequency lemma.
    count = 0
    for b in (Fraction(2, 5), Fraction(1, 7)):
        for r in range(1, 51):
            for k in range(2, 65):
                h = Fraction(1)
                while b*h*r*k >= 1:
                    h *= b
                H = r*k*k*h
                assert 1 <= r*k*h < 1/b
                assert r*h <= 1/b and h*H < 1/b**2
                assert k <= H < k/b
                count += 1
    print("Cylinder choices and frequency scales:", count)


def check_code():
    assert 3**2 > 7
    assert Fraction(7, 8)**2 - Fraction(1, 8) == Fraction(41, 64)
    assert 1 - Fraction(5, 6) == Fraction(1, 6)
    for key, bit in product(range(3), range(2)):
        digit = 2*key + bit
        assert digit <= 5 and divmod(digit, 2) == (key, bit)
    tables = words = prefixes = 0
    for m, n in [(1, 5), (2, 3), (3, 2)]:
        # Once the key is fixed the mask is deterministic. Test every mask.
        length = 2*m*n
        for j in range(1, length+1):
            report_level = (j-1)//(2*m)+1
            assert report_level <= j < 1+j*j
        for hidden in product((False, True), repeat=n):
            reports = Counter()
            for word in product(range(3), repeat=m*n):
                bits = 0
                for i, digit in enumerate(word):
                    # Base four packs each report into two bits, including 00.
                    bits = 4*bits + (0 if hidden[i//m] else digit)
                reports[bits] += 1
                words += 1
            multiplicity = 3**(m*sum(hidden))
            assert len(reports)*multiplicity == 3**(m*n)
            assert set(reports.values()) == {multiplicity}
            for used in range(length+1):
                # Odd lengths test observing just the first bit of a report.
                buckets = Counter()
                for bits, mass in reports.items():
                    buckets[bits >> (length-used)] += mass
                assert sum(buckets.values()) == 3**(m*n)
                assert min(buckets.values())*3**used >= 3**(m*n)
                prefixes += len(buckets)
            tables += 1
    print("Masks, input words, compatible bit prefixes:", tables, words, prefixes)


def check_selection():
    # The forced digit is additional precisely when rho < 1.
    count = 0
    for den in range(1, 21):
        for num in range(den+1):
            hidden = 0
            for k in range(1, 513):
                hidden += (k == 1 or k*num//den > (k-1)*num//den)
                assert hidden == k*num//den + (num < den)
                assert abs(den*hidden - k*num) <= den
                count += 1
    # Exact arithmetic at the endpoints of long blocks, without iterating
    # through the interior of a block one digit at a time.
    pairs = [(0, 0), (0, 1), (1, 1), (Fraction(1, 3), Fraction(4, 5))]
    for lo, hi in pairs:
        total = 0
        for j in range(1, 13):
            first, end = 2**(j*j), 2**((j+1)**2)-1
            rho = Fraction(lo if j % 2 else hi)
            total += int((end-first+1)*rho) + (rho < 1)
            assert abs(total-end*rho) <= first
            assert j <= total <= end
    # Chosen keys share arbitrarily long initial zero strings in the
    # analogous infinite family. The finite sample includes the limit key.
    keys = ["0"*d+"1"+"0"*(11-d) for d in range(7, -1, -1)] + ["0"*12]
    for j in range(1, 13):
        priority = {}
        for index, key in enumerate(keys[:j]):
            priority.setdefault(key[:j], index)
        assert len(priority) <= j
        for i, key in enumerate(keys[:j]):
            if all(key[:j] != x[:j] for x in keys[:i]):
                assert priority[key[:j]] == i
    print("Partial counts, long block endpoints, priority tests:", count, 12*len(pairs), 12)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for this verification.")
    check_polynomial()
    check_scales()
    check_code()
    check_selection()
