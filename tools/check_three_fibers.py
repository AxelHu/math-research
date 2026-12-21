"""Completely split three-value pencils of low degree and a four-value example.

We normalize a triple of poles to infinity, zero, one and enumerate
possible pole sets only. The monic square test recovers every completion.
"""

from collections import Counter
from itertools import combinations, permutations
from math import comb, prod


def multiply(a, b, p):
    out = [0]*(len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return [x % p for x in out]


def polynomial(roots, p):
    f = [1]
    for r in roots:
        f = multiply(f, [-r, 1], p)
    return f


def monic_sqrt(f, p):
    """Find the unique possible monic root from the leading coefficients."""
    h = (len(f)-1)//2
    assert len(f) == 2*h+1 and f[-1] == 1
    d = [0]*h + [1]
    half = (p+1)//2
    for i in reversed(range(h)):
        cross = sum(d[j]*d[h+i-j] for j in range(i+1, h))
        d[i] = (f[h+i]-cross)*half % p
    if multiply(d, d, p) == f:
        return d
    return None


def value(coeffs, x, p):
    result = 0
    for c in reversed(coeffs):
        result = (result*x + c) % p
    return result


def completions(roots, p):
    """Find unordered complementary fibers by testing square polynomials."""
    a = polynomial(roots, p)
    a2 = multiply(a, a, p) + [0, 0]
    rest = sorted(set(range(p)).difference(roots))
    r = polynomial(rest, p)
    assert len(r) == len(a2)
    for t in range(1, (p+1)//2):
        d = monic_sqrt([(x + t*t*y) % p for x, y in zip(r, a2)], p)
        if d is None:
            continue
        b = [(x+t*y) % p for x,y in zip(d, a+[0])]
        c = [(x-t*y) % p for x,y in zip(d, a+[0])]
        assert multiply(b, c, p) == r
        left = tuple(x for x in rest if not value(b, x, p))
        right = tuple(x for x in rest if not value(c, x, p))
        assert len(left) == len(right) == len(a) and set(left).isdisjoint(right)
        yield (roots + (p,), left, right)


def normalize(triple, p):
    """Projectivity sending the ordered triple to infinity, zero, one."""
    def bracket(x, y):
        if x == y:
            return 0
        if x == p:
            return 1
        if y == p:
            return -1
        return x-y

    a,b,c = triple
    out = []
    for x in range(p+1):
        u = bracket(x, b)*bracket(c, a) % p
        v = bracket(x, a)*bracket(c, b) % p
        out.append(u*pow(v, -1, p) % p if v else p)
    assert [out[i] for i in triple] == [p, 0, 1]
    return out


def unordered(parts):
    return tuple(sorted(tuple(sorted(f)) for f in parts))


def orbit(parts, p):
    """List every normalized partition in a projective orbit once."""
    normalized = set()
    fixed = permute = 0
    base = unordered(parts)
    for block in parts:
        for t in permutations(block, 3):
            g = normalize(t, p)
            image = tuple(tuple(sorted(g[x] for x in f)) for f in parts)
            normalized.add(unordered(image))
            fixed += image == parts
            permute += unordered(image) == base
    h = len(parts[0])
    assert len(normalized)*permute == 3*h*(h-1)*(h-2)
    return normalized, fixed, permute

def survey(p):
    """The integer p represents the point at infinity."""
    h = (p+1)//3
    squares = {i*i % p for i in range(1, p)}
    seen, expected = set(), set()
    distribution = Counter()
    tested = passed = 0
    for extra in combinations(range(2, p), h-3):
        tested += 1
        roots = (0, 1) + extra
        # At finite a in A the value R(a) is -1/A'(a).
        for x in roots:
            if -prod(x-y for y in roots if x != y) % p not in squares:
                break
        else:
            passed += 1
            for parts in completions(roots, p):
                key = unordered(parts)
                assert key not in seen
                seen.add(key)
                if key in expected:
                    continue
                orb, fixed, permute = orbit(parts, p)
                assert key in orb and expected.isdisjoint(orb)
                expected.update(orb)
                distribution[fixed, permute] += 1
                print("class", p, fixed, permute, len(orb), key)
    assert seen == expected and tested == comb(p-2, h-3)
    reference = {
        11: (9, 3, 6, {(4,24):2}),
        17: (455, 35, 40, {(6,12):1, (6,36):1}),
        23: (20349, 315, 168, {(2,12):1, (8,16):1, (8,48):1}),
        29: (888030, 3780, 504, {(1,6):1, (10,20):1, (10,60):1}),
    }
    assert (tested, passed, len(seen), dict(distribution)) == reference[p]
    print("survey", p, tested, passed, len(seen), sorted(distribution.items()))


def difference(a, b, p):
    return [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p
            for i in range(max(len(a), len(b)))]


def derivative(a, p):
    return [(i*x) % p for i, x in enumerate(a) if i]


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def remainder(a, b, p):
    r = trim(list(a))
    lead_inverse = pow(b[-1], -1, p)
    while len(r) >= len(b):
        q = r[-1]*lead_inverse % p
        j = len(r)-len(b)
        for i, x in enumerate(b):
            r[i+j] = (r[i+j]-q*x) % p
        trim(r)
    return r


def gcd(a, b, p):
    a, b = trim(list(a)), trim(list(b))
    while b:
        a, b = b, remainder(a,b,p)
    factor = pow(a[-1], -1, p)
    return [x*factor % p for x in a]


def determinant(rows, p):
    n = len(rows)
    out = 1
    a = [list(row) for row in rows]
    for i in range(n):
        k = next(k for k in range(i,n) if a[k][i])
        if k != i:
            a[i], a[k] = a[k], a[i]
            out = -out
        out = out*a[i][i] % p
        inv = pow(a[i][i], -1, p)
        for k in range(i+1,n):
            m = inv*a[k][i] % p
            a[k] = [(v-m*w) % p for v,w in zip(a[k], a[i])]
    return out


def critical_examples():
    p = 23
    a = polynomial([0,1,4,6,8,11,12], p)
    b = polynomial([7,9,10,13,14,16,17,20], p)
    c = polynomial([2,3,5,15,18,19,21,22], p)
    assert c == difference(b, [-x for x in a], p)
    j = difference(multiply(derivative(b,p), a,p), multiply(b, derivative(a,p),p),p)
    d = [3,11,1]
    assert gcd(j, derivative(j,p),p) == [1]
    norm = difference(multiply(b,c,p), [-x for x in multiply(a,a,p)],p)
    assert gcd(j, norm,p) == d
    assert not remainder(difference(b, multiply([3,9],a,p),p), d,p)
    print("Eight-sheeted example over 23 checked.")

    p = 29
    a = polynomial([0,1,3,4,6,11,12,13,15], p)
    b = polynomial([5,8,9,14,16,20,21,23,25,27], p)
    c = polynomial([2,7,10,17,18,19,22,24,26,28], p)
    assert c == difference(b, [5*x for x in a], p)
    j = difference(multiply(derivative(b,p), a,p), multiply(b, derivative(a,p),p),p)
    assert len(j) == 19 and j[-1] == 1
    assert gcd(j, a,p) == gcd(j, derivative(j,p),p) == [1]
    rows = []
    for i in range(18):
        u = [1]
        for w in [a]*(17-i) + [b]*i:
            u = remainder(multiply(u, w, p), j,p)
        rows.append(u + [0]*(18-len(u)))
    det = determinant(rows, p)
    print("Degree ten at 29, critical value determinant", det)
    assert det == 15
    # A polynomial inverse on the entire critical scheme.
    ell = [2, 14, 16, 19, 6, 9, 2, 4, 18, 24, 21, 11, 23, 3, 17, 28, 3, 9]
    expected = remainder([0] + rows[0], j, p)
    got = [sum(t*r[k] for t,r in zip(ell, rows)) % p for k in range(18)]
    assert trim(got) == expected


def four_values():
    """Compute over the prime field, detecting F_343 by x^343-x."""
    p = 7
    # Write (x+i)^43 = u + iv with i^2 = -1.
    u, v = [0]*44, [0]*44
    for k in range(44):
        target = (u, v)[k%2]
        target[43-k] = comb(43,k)*(-1)**(k//2) % p
    trim(v)
    a = difference(multiply(u,u,p), [2*c for c in multiply(v,v,p)], p)
    b = multiply(u,v,p)
    assert (len(a), len(b)) == (87, 86) and gcd(a,b,p) == [1]
    source = [0,p-1] + [0]*341 + [1]
    assert len(gcd(source,b,p)) == 86  # 85 finite poles and infinity.
    sizes = [len(gcd(source, difference(a, [t*c for c in b], p), p))-1
             for t in range(p)]
    assert sizes == [86, 86, 0, 0, 0, 0, 86]

    # The two fibers over the roots of y^2+2 together have two
    # points of multiplicity 43 and 86 simple points.
    r = difference(multiply(a,a,p), [-2*c for c in multiply(b,b,p)], p)
    d = [1,0,1]
    # Conjugate fibers have the same multiplicity pattern.
    assert len(r) == 173
    repeated = [1]
    for _ in range(42):
        repeated = multiply(repeated, d, p)
    assert not remainder(r, multiply(repeated, d, p), p)
    assert gcd(r, derivative(r,p),p) == repeated
    print("Four values at 343, fiber sizes 86 and mixed indices 1, 43.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    critical_examples()
    four_values()
    for p in (11, 17, 23, 29):
        survey(p)
