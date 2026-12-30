"""Independent checks on link coefficients, KL recursion and matrix slices.

Run with Python 3.10 or later. Coefficients are integers except for the
explicit modular transverse-algebra tests at the end.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from math import factorial

from wheel_readout import clean, numerator


@cache
def length(w):
    return sum(a > b for a, b in combinations(w, 2))


def swap(w, i):
    return w[:i] + (w[i+1], w[i]) + w[i+2:]


@cache
def lower(x, y):
    """Bruhat comparison by all sorted prefixes."""
    if length(x) > length(y):
        return False
    return all(a <= b for i in range(1, len(x))
               for a, b in zip(sorted(x[:i]), sorted(y[:i])))


@cache
def shorter(y, i):
    return tuple(z for z in permutations(range(len(y)))
                 if z[i] > z[i+1] and length(z) < length(y)
                 and (length(y)-length(z)) % 2 and lower(z, y))


def add(dst, src, offset=0, scale=1):
    for degree, coeff in src.items():
        dst[degree+offset] += scale*coeff


@cache
def kl(x, y):
    """Ordinary right-descent recursion, no fully commutative shortcut."""
    if x == y:
        return Counter({0: 1})
    if not lower(x, y):
        return Counter()
    i = next(i for i in range(len(x)-1) if y[i] > y[i+1])
    u, t = swap(x, i), swap(y, i)
    c = int(length(u) < length(x))
    out = Counter()
    add(out, kl(u, t), 1-c)
    add(out, kl(x, t), c)
    for z in shorter(t, i):
        if lower(x, z):
            mu = kl(z, t)[(length(t)-length(z)-1)//2]
            if mu:
                add(out, kl(x, z), (length(y)-length(z))//2, -mu)
    assert out[0] == 1 and min(out.values()) >= 0
    return clean(out)


def join(e, i):
    a, b = e[i:i+2]
    assert a != i+1 and max(a, b) >= 0
    f = list(e)
    f[i:i+2] = i+1, i
    if a >= 0:
        f[a] = b
    if b >= 0:
        f[b] = a
    return tuple(f)


def diagrams(r):
    """Left multiplication stacks at the top. Record both permutation and web."""
    current = {tuple(range(r)): tuple(reversed(range(2*r)))}
    by_web = {}
    while current:
        nxt = {}
        for w, e in current.items():
            assert e not in by_web
            by_web[e] = w
            for i in range(r-1):
                a, b = w.index(i), w.index(i+1)
                if a > b or max(w[:a], default=-1) > i+1 or min(w[b+1:], default=r) < i:
                    continue
                # Any newly introduced 321 would contain the swapped values.
                v = list(w)
                v[a], v[b] = i+1, i
                v = tuple(v)
                f = join(e, i)
                assert nxt.setdefault(v, f) == f
        current = nxt
    return by_web


def endpoints(e):
    return sum(j+1 for i, j in enumerate(e) if j > i)


def web(r, s):
    """Apply the long word directly via the local reconnections."""
    e = (-1,)*(r-s) + tuple(reversed(range(r-s, r+s)))
    out = {e: Counter({0: 1})}
    for t in range(1, r):
        for i in reversed(range(t)):
            nxt = defaultdict(Counter)
            for e, a in out.items():
                if e[i] == i+1:
                    add(nxt[e], a, 1, -1)
                    continue
                add(nxt[e], a)
                if max(e[i:i+2]) >= 0:
                    f = join(e, i)
                    shift = 1 + endpoints(e) - endpoints(f)
                    assert shift >= 0 and shift % 2 == 0
                    add(nxt[f], a, shift//2)
            out = {e: clean(a) for e, a in nxt.items() if any(a.values())}
    return out


def monomials(data):
    """Expand products in x directly. All pair endpoints are disjoint."""
    out = Counter()
    for e, a in data.items():
        arcs = [(i, j) for i, j in enumerate(e) if i < j]
        for choices in product(range(2), repeat=len(arcs)):
            x = [0]*len(e)
            deg = 0
            for (i, j), left in zip(arcs, choices):
                x[i if left else j] = 1
                if left:
                    deg += (j-i+1)//2
            for d, c in a.items():
                out[tuple(x), d+deg] += c*(-1)**sum(choices)
    return clean(out)


def simple(w):
    return not any(b < a < d < c or a < c < b < d
                   for a, b, c, d in combinations(w, 4))


def permanent(r, starts):
    table = Counter({0: 1})
    for i in range(1, len(starts)+1):
        nxt = Counter()
        for mask, count in table.items():
            for j, c in enumerate(starts):
                bit = 1 << j
                if not mask & bit and i <= c < i+r:
                    nxt[mask | bit] += count
        table = nxt
    return table[(1 << len(starts))-1]


def check_diagrams(maxrank=6):
    count = 0
    for r in range(1, maxrank+1):
        full = diagrams(r)
        one = tuple(range(r))
        for s in range(r+1):
            p = r+s
            data = web(r, s)
            assert monomials(data) == numerator(p, r)
            found = set()
            for e, w in full.items():
                if any(j >= p for j in e[p:]):
                    continue
                f = tuple(j if j < p else -1 for j in e[:p])
                assert f not in found
                found.add(f)
                deg = length(w) + sum(range(r+1, p+1)) - endpoints(f)
                y = tuple(r-1-i for i in w)
                coeff = kl(one, y)
                assert deg >= 0 and deg % 2 == 0
                assert data[f] == {d+deg//2: n for d, n in coeff.items()}
                assert (sum(coeff.values()) == 1) == simple(w)
            assert found == data.keys()
            count += len(found)
        print("KL and monomials", r, len(full), "full diagrams")
    print("KL shifts and smoothness tests", count)


def qfactorial(s):
    out = Counter({0: 1})
    for j in range(1, s+1):
        nxt = Counter()
        for d in range(j):
            add(nxt, out, d)
        out = nxt
    return out


def check_boards(maxrank=9):
    total = short = 0
    for r in range(1, maxrank+1):
        for s in range(1, r+1):
            data = web(r, s)
            fac = factorial(s)
            top = 0
            for e, a in data.items():
                total += 1
                mu = sum(a.values())
                assert min(a.values()) > 0 and 0 < mu <= fac
                top = max(top, mu)
                starts = [i+1 for i, j in enumerate(e) if j == i+1]
                if len(starts) < s:
                    assert 2*mu <= fac
                    continue
                short += 1
                assert permanent(r, starts) == mu
                assert (mu == fac) == (s <= starts[0] and starts[-1] <= r)
                if starts[-1]-starts[0] == 2*(s-1):
                    h = Counter()
                    add(h, a, -min(a))
                    assert (h == qfactorial(s)) == (mu == fac)
            assert (top == fac) == (r >= 3*s-2)
            assert (top > 1) == (r >= 4 and s >= 2)
        print("length bounds", r)
    print("patterns and all-short tests", total, short)


def echelon(rows, modulus):
    pivots = {}
    # Small leading monomials first. Eliminate *all* old pivot columns
    # on insertion, keeping the multiples in the next degree sparse.
    for row in sorted(filter(bool, rows), key=max):
        out = Counter()
        for m, v in row.items():
            if m in pivots:
                for u, a in pivots[m].items():
                    if u != m:
                        out[u] -= v*a
            else:
                out[m] += v
        row = {m: a % modulus for m, a in out.items() if a % modulus}
        while row:
            key = max(row)
            if key not in pivots:
                inv = pow(row[key], -1, modulus)
                pivots[key] = {m: a*inv % modulus for m, a in row.items()}
                break
            mult = row[key]
            for m, a in pivots[key].items():
                v = (row.get(m, 0)-mult*a) % modulus
                if v:
                    row[m] = v
                else:
                    row.pop(m, None)
    return pivots


def transverse(lines, modulus):
    """Direct Macaulay matrices of (I+z A_r)...(I+z A_1)-I.

    Each A_i = y_i (1,l_i)^T (-l_i,1). A monomial is a packed
    exponent vector with four bits per variable. Stop before any carry.
    """
    from math import comb, prod
    r = len(lines)
    variables = [1 << (4*i) for i in range(r)]
    prev = {}
    for d in range(1, 16):
        new = [Counter() for _ in range(4)]
        for chosen in combinations(range(r), d):
            m = sum(variables[i] for i in chosen)
            l = [lines[i] for i in chosen]
            inner = prod(x-y for x, y in zip(l, l[1:]))
            outer = (-l[0], 1, -l[0]*l[-1], l[-1])
            for row, coeff in zip(new, outer):
                row[m] = coeff*inner
        def rows():
            yield from new
            for row in prev.values():
                for var in variables:
                    yield {m+var: v for m, v in row.items()}
        prev = echelon(rows(), modulus)
        dim = comb(d+r-1, d) - len(prev)
        if dim == 0:
            return
        yield dim
    raise RuntimeError("raise monomial packing width")


def check_slices():
    lines = [7, 19, 37, 53, 149, 307, 412, 935]
    expected = [0, 1, 1, 1, 2, 3, 8, 17, 56, 155, 608]
    for r in range(1, len(expected)):
        e = tuple(i ^ 1 for i in range(2*r))
        a = web(r, r)[e]
        h = [a[d] for d in range(min(a), max(a)+1)]
        assert sum(h) == expected[r]
        if r <= len(lines):
            b = [1, *transverse(lines[:r], 10007)]
            assert h == b, (r, h, b)
            print("matrix slice", r, b, sum(b))
        else:
            print("web only", r, h, sum(h))


if __name__ == "__main__":
    check_diagrams()
    check_boards()
    check_slices()
