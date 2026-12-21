"""Exact finite checks accompanying Sections 1, 4 and 5. Standard library only."""
from fractions import Fraction
from itertools import product
from math import comb


def maximum_window(m, length):
    # Either parity, including truncated windows.
    result = 0
    for parity in (0, 1):
        row = [comb(m, i) for i in range(parity, m + 1, 2)]
        hit = sum(row[:length])
        result = max(result, hit)
        for j in range(length, len(row)):
            hit += row[j] - row[j-length]
            result = max(result, hit)
    return result


def check_levels():
    count = 0
    for length in range(1, 66):
        last = 0
        for j in range(1, 66):
            m = 2*j
            best = maximum_window(m, length)
            centre = sum(comb(m, i) for i in range(j-length+1, j+length, 2)
                         if 0 <= i <= m)
            assert centre == best == 2*maximum_window(m-1, length)
            assert best <= 2**(m-1)
            if last:
                # V_m^(1/m) >= V_(m-2)^(1/(m-2)).
                assert best**(m-2) >= last**m
            last = best
            count += 1
    print("Exact maxima and normalized densities at", count, "even/odd layer pairs.")


def check_small_example():
    # Bit 1 is the positive spin.
    words = list(product([0, 1], repeat=3))
    weights = {x: Fraction(1, 3)**abs(sum(x)-1) for x in words}
    for x in words:
        for i in range(3):
            y = x[:i] + (1-x[i],) + x[i+1:]
            assert 3*weights[x] >= weights[y]
    for face in product([0, 1, None], repeat=3):
        hits = sum(sum(w) == 1 and all(b is None or a == b for a,b in zip(w,face))
                   for w in words)
        assert hits**15 <= 2**(8*face.count(None))
    mass = sum(wx for w,wx in weights.items() if sum(w) == 1) / sum(weights.values())
    assert mass == Fraction(27, 40) and mass**5 > Fraction(3, 4)**7
    print("Three bits, all faces, exact fifth-power gap", mass**5-Fraction(3, 4)**7)


def check_residues():
    checked = 0
    for m in range(1, 129):
        row = [comb(m, i) for i in range(m+1)]
        peak = max(row)
        assert (m+1)*peak**2 <= 2**(2*m)
        for modulus in range(2, 13):
            maximum = max(sum(row[a::modulus]) for a in range(modulus))
            assert 2*maximum <= 2**m
            assert modulus*maximum <= 2**m + 2*modulus*peak
            checked += 1
    print("Residue and peak bounds for", checked, "size/modulus pairs.")


def check_restriction(depth, length, profile, tally):
    # The full tree is indexed by 1 at the root and 2*i, 2*i+1 at its children.
    # Counts alone determine the positions read at each stage, up to permutations.
    n = 2**depth
    assert len(profile) == n and all(0 <= c <= length for c in profile)
    fresh = [0]*n + list(profile)

    def descendants(i):
        left, right = i, i+1
        while left < 2*n:
            yield from range(left, right)
            left *= 2
            right *= 2

    while True:
        for i in range(n-1, 0, -1):
            fresh[i] = fresh[2*i] + fresh[2*i+1]
        active = {i for i, c in enumerate(fresh) if c >= length}
        if len(active) < depth:
            assert fresh[1] <= depth*length
            return
        sizes = [int(i in active) for i in range(2*n)]
        for i in range(n-1, 0, -1):
            sizes[i] += sizes[2*i] + sizes[2*i+1]
        root = max(i for i in active if sizes[i] >= depth)
        nodes = active.intersection(descendants(root))
        b = len(nodes)
        assert depth <= b < 2*depth and fresh[root] <= (b+1)*length
        assert all(i == root or i//2 in nodes for i in nodes)
        large = {i for i in nodes if fresh[i]**3 >= depth*length**3}
        if 4*len(large) >= b:
            case = "large"
            read = [root]
        else:
            small = nodes - large
            tops = [i for i in small if i//2 not in small]
            assert sum(sizes[i] for i in tops) == len(small)
            for i in tops:
                assert active.intersection(descendants(i)) <= small
            long = [i for i in tops if sizes[i]**3 >= depth**2]
            if 4*sum(sizes[i] for i in long) >= b:
                case = "long"
                read = long
                assert sum(fresh[i] for i in read)**3 <= 8*depth**2*length**3
            else:
                case = "short"
                read = [root]
                short = [sizes[i] for i in tops if i not in long]
                assert 2*sum(short) > b
                assert sum(c*c for c in short)**3 <= b**3*depth**2
        tally[case] += 1
        positions = [j for i in read for j in descendants(i) if j >= n]
        assert len(set(positions)) == len(positions)
        k = sum(fresh[j] for j in positions)
        assert 0 < k <= 2*depth*length
        for j in positions:
            fresh[j] = 0


def check_connected():
    # Small L is enough for the combinatorics. No probability estimate for
    # small d is inferred from this enumeration.
    tally = dict(large=0, long=0, short=0)
    checked = 0
    for depth, length in [(3, 2), (4, 1)]:
        for profile in product(range(length+1), repeat=2**depth):
            check_restriction(depth, length, profile, tally)
            checked += 1
    for support in [{0}, {0, 4}, set(range(64))]:
        profile = [int(i in support) for i in range(64)]
        check_restriction(6, 1, profile, tally)
        checked += 1
    assert all(tally.values())
    print("Checked", checked, "fresh-count profiles. Stages by case", tally)


def check_tree():
    # Eight leaves of two bits. The weights are powers of a rational number.
    depth, n = 3, 16
    # Vary the rates by level, in units of the natural logarithm of two.
    costs = [2, 2, 1, 1]
    nodes = [(a, 2 << h, costs[h]) for h in range(depth+1)
             for a in range(0, n, 2 << h)]
    weights = []
    for x in range(1 << n):
        energy = sum(c*abs(2*((x >> a) & ((1 << b)-1)).bit_count()-b)
                     for a,b,c in nodes)
        weights.append(energy)
    assert max(abs(e-weights[x ^ (1 << i)]) for x,e in enumerate(weights)
               for i in range(n)) <= 2*sum(costs)
    scale = max(weights)
    for a,b,c in nodes:
        hist = [0]*(b + 1)
        for x,e in enumerate(weights):
            k = ((x >> a) & ((1 << b)-1)).bit_count()
            hist[k] += 2**(scale-e)
        base = [v*2**(c*abs(2*k-b)) for k,v in enumerate(hist)]
        assert base == base[::-1]
        assert all(base[j] <= base[j+1] for j in range(b//2))
        for j in range(1,b//2+1):
            assert sum(hist[b//2+j:])*2**(2*c*j) <= sum(hist)
    print("Checked", len(weights), "configurations for edge ratios, exterior weights and tails.")


if __name__ == "__main__":
    check_small_example()
    check_levels()
    check_residues()
    check_connected()
    check_tree()
