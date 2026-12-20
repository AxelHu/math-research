"""Finite checks for return-entropy. Uses Python 3.10+ and integer arithmetic."""

from itertools import product
from math import gcd, prod


def require(result, detail):
    if not result:
        raise ArithmeticError(detail)


def exponent(n, prime):
    """Prime exponent of a positive integer."""
    power = 0
    while n % prime == 0:
        n //= prime
        power += 1
    return power


def nearest(numerator, denominator):
    return (2 * numerator + denominator) // (2 * denominator)


def check_polygons(p, q, mesh=8):
    # Use s = i log(p)/mesh and t = j log(q)/mesh. Raising the
    # archimedean test to mesh makes both endpoint decisions exact.
    primes = [r for r in (2, 3, 5, 7) if p * q % r == 0]
    require(prod(r**exponent(p*q, r) for r in primes) == p*q, "factor list")
    kappa = 4 * p * q
    samples = [(a, b) for b in (1_000_003, p**2*q**3, 2*p*q, 127)
               for a in {0, 1, 2, b//2, b//3, b-1} if 0 <= a < b]
    counts = dict(covered=0, exact=0, forced=0, missed=0)
    for i, j in product(range(6 * mesh + 1), repeat=2):
        slots = {r: i*exponent(p, r) + j*exponent(q, r) for r in primes}
        lattice = prod(r**(slots[r] // mesh) for r in primes)
        low = p**(i//mesh) * q**(j//mesh)
        high = p**(-(-i//mesh)) * q**(-(-j//mesh))
        scale = p**i * q**j
        require(lattice % low == high % lattice == 0, (p, q, i, j))
        require(lattice**mesh <= scale <= high**mesh, "rounding")
        for a, b in samples:
            normal = nearest(a * lattice, b)
            diff = abs(a*lattice - normal*b)
            inside = (kappa*diff)**mesh * scale <= (lattice*b)**mesh
            upper = nearest(a * high, b)
            residue = abs(a*high - upper*b)
            denominator = high // gcd(high, upper)
            fits = all(mesh*exponent(denominator, r) <= slots[r] for r in primes)
            reverse = fits and (kappa*residue)**mesh * scale <= (high*b)**mesh
            require(inside == reverse, (a, b, i, j, "membership"))
            if inside:
                counts["covered"] += 1
                counts["exact"] += int(diff == 0)
                require(upper*lattice == normal*high, "wrong lifted center")
                require(4*residue <= b, "upper rounding")
                require((kappa*(b-diff))**mesh * scale > (lattice*b)**mesh,
                        "second center")
            else:
                counts["missed"] += 1
            lower = nearest(a * low, b)
            if abs(a*low - b*lower) * kappa * p * q < b:
                counts["forced"] += 1
                require(inside and lower*lattice == normal*low, "lower rounding")
    require(all(counts.values()), "degenerate test sample")
    print("polygon", p, q, counts)


def check_squares(p, q):
    # Count the shifted and unshifted grids separately. Test every jump
    # of either empirical tail, including ties and zero.
    checks = 0
    for size in (1, 2, 3, 8, 15):
        for mod in (p*q, 2*p*q, 127, 781, 1009, p**size*q**size + 1):
            for a in {0, 1, mod//3, mod//2, mod - 1}:
                def distance(i, j):
                    v = (a * pow(p, i, mod) * pow(q, j, mod)) % mod
                    return min(v, mod-v)

                indices = list(product(range(size), repeat=2))
                low = [distance(i, j) for i, j in indices]
                high = [distance(i+1, j+1) for i, j in indices]
                require(sum(x*x for x in high) <= (p*q)**2 * sum(x*x for x in low),
                        "mean square")
                for level in set(low + high):
                    diff = sum(x >= level for x in low) - sum(x >= level for x in high)
                    require(abs(diff) <= 2*size-1, "boundary loss")
                    checks += 1
    print("square thresholds", p, q, checks)


def check_group_charge():
    # Two prime coordinates, seven sections, with ties and collisions
    # of the selected maxima. Set h=4 and eta=1/2.
    h = 4
    choices = ((0, 0), (0, 1), (1, 1), (3, 0), (0, 3))
    count = tied = shared = 0
    for data in product(choices, repeat=7):
        picks = [max(range(len(data)), key=lambda i: data[i][j]) for j in (0, 1)]
        shared += int(picks[0] == picks[1])
        tied += int(any(sum(row[j] == data[i][j] for row in data) > 1
                        for j, i in enumerate(picks)))
        slack = sum(map(sum, data)) - sum(data[i][j] for j, i in enumerate(picks))
        gap = max(0, slack-h)
        charged = sum(2*h for row in data if 2*sum(row) >= h)
        require(charged <= 4*gap + 8*h, "interval charge")
        count += 1
    print("line groups", count, "tied", tied, "same interval", shared)


def check_digits(base, length=3):
    lower = -((base-1)//2)
    words = list(product(range(lower, lower+base), repeat=length))

    def value(word):
        return sum(base**i * digit for i, digit in enumerate(reversed(word)))

    full = {w: value(w) for w in words}
    modulus = base**length
    require(len({v % modulus for v in full.values()}) == modulus, "digit ranges")
    negative = 0
    for a, b in product(words, repeat=2):
        for m in range(length):
            suffix = value(a[length-m:]) + value(b[length-m:])
            carry = suffix // (base**m)
            negative += int(carry < 0)
            residue = (full[a] + full[b]) % modulus
            predicted = (a[length-m-1] + b[length-m-1] + carry) % base
            require(predicted == residue // (base**m) % base, "signed carry")
    require(negative > 0, "negative carries missing")
    print("digit tests", base, length*len(words)**2, "negative", negative)


def main():
    for p, q in ((2, 3), (6, 12), (6, 15), (6, 2), (2, 6), (12, 18), (8, 45)):
        check_polygons(p, q)
        check_squares(p, q)
    check_group_charge()
    for base in (3, 4, 6):
        check_digits(base)
    for d in range(3, 42, 2):
        order = 2**d - 1
        require(gcd(order, 6) == 1 and pow(2, d, order) == 1, "exact return")
    print("PASS")


if __name__ == "__main__":
    main()
