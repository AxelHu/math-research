"""Finite checks for Fixed-weight cancellation and the cost of scheduled writes.

Python 3.10+, standard library. The proof for all dimensions is in the paper.
"""
from itertools import product


def require(ok, message):
    if not ok:
        raise ValueError(message)


def differences(points):
    return {
        tuple(x - y for x, y in zip(a, b))
        for a in points for b in points
    }


def check_packing():
    # Construct P from the three perfect matchings by counting contributions.
    edges = [(0, 1), (2, 3), (0, 2), (1, 3), (0, 3), (1, 2)]
    active = set()
    enlarged = set()
    for z in product(range(3), repeat=4):
        counts = [0, 0, 0]
        for index, edge in enumerate(edges):
            if all(z[i] - int(i in edge) in (0, 1) for i in range(4)):
                counts[index // 2] += 1
        require(max(counts) - min(counts) <= 1, ("matching", z))
        if len(set(counts)) > 1:
            active.add(z)
        if max(z.count(0), z.count(2)) <= 2:
            enlarged.add(z)
    require(len(active) == 54 and len(enlarged) == 63, "point counts")
    require(active == {z for z in enlarged if z.count(1) <= 2}, "table")
    colors = {
        (a + 3*b + 23*c + 53*d) % 67 for a, b, c, d in active
    }
    require(len(colors) == len(active), "collision modulo 67")
    signed = {
        z for z in product(range(-2, 3), repeat=4)
        if sum(max(0, i) for i in z) <= 4
        and sum(max(0, -i) for i in z) <= 4
    }
    require(differences(active) == signed == differences(enlarged), "differences")
    require(len(signed) == 499, "difference count")
    print("packing: 54 colors used, 63 enlarged sites, 499 differences")


def cube_support(f, d):
    """Sum absolute face sums, returning None if any has magnitude > 1."""
    total = 0
    for fixed in range(1 << d):
        sums = {}
        for x, value in f.items():
            key = fixed & x
            sums[key] = sums.get(key, 0) + value
        if any(abs(t) > 1 for t in sums.values()):
            return None
        total += sum(abs(t) for t in sums.values())
    return total


def check_layer(d, r):
    layer = [i for i in range(1 << d) if i.bit_count() == r]
    valid = 0
    for values in product((-1, 0, 1), repeat=len(layer)):
        f = {x: v for x, v in zip(layer, values) if v}
        if not f:
            continue
        output = cube_support(f, d)
        if output is None:
            continue
        valid += 1
        moment = 0
        for mask in range(1 << d):
            if mask.bit_count() <= r:
                upper = sum(v for x, v in f.items() if x & mask == mask)
                moment += 3**mask.bit_count() * upper**2
        require(output * 4**r == (1 << d) * moment, ("moment", f))
        # Test every choice of slice, using the larger support first.
        for bit in range(d):
            slices = [{}, {}]
            for x, v in f.items():
                reduced = (x & ((1 << bit) - 1)) | ((x >> (bit + 1)) << bit)
                slices[(x >> bit) & 1][reduced] = v
            large, small = sorted(slices, key=len, reverse=True)
            a, b = cube_support(large, d-1), cube_support(small, d-1)
            require(a is not None and b is not None, ("slice", f, bit))
            require(output >= 2*a + b, ("induction", f, bit))
        if len(f).bit_count() == 1:
            k = len(f).bit_length() - 1
            require(output * 2**k >= (1 << d) * 3**k, ("power of two", f))
    return valid


def check_products():
    for k in range(1, 6):
        f = {}
        for word in product(range(2), repeat=k):
            site = sum(1 << (2*i + bit) for i, bit in enumerate(word))
            f[site] = (-1)**sum(word)
        require(cube_support(f, 2*k) == 6**k, ("sharp product", k))
        signs = {x: (-1)**x.bit_count() for x in range(1 << k)}
        require(cube_support(signs, k) == 2**k, ("all layers", k))
    print("sharp products and mixed layers: k = 1,...,5")


if __name__ == "__main__":
    check_packing()
    for d in range(1, 6):
        totals = [check_layer(d, r) for r in range(d + 1)]
        print(f"admissible nonzero tables for d={d} by weight: {totals}")
    check_products()
    print("PASS")
