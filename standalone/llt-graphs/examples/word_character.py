"""Compute the full multilinear lower bound and the actual LLT coefficient."""
from collections import Counter, defaultdict
from itertools import combinations
from functools import cache
from math import factorial, prod


def partitions(n, size):
    if n == 0:
        yield ()
        return
    for t in range(min(n, size), 0, -1):
        for tail in partitions(n-t, t):
            yield (t,)+tail


def balanced(p, r):
    return tuple(tuple((v+r-1-j)//r for v in p) for j in range(r))


def moves(s):
    for c, p in enumerate(s):
        for i, a in enumerate(p):
            if a and (i+1 == len(p) or a > p[i+1]):
                q = p[:i]+(a-1,)+p[i+1:]
                yield c, i, s[:c]+(q,)+s[c+1:]


def key(s):
    m = len(s[0])
    while m and not any(row[m-1] for row in s):
        m -= 1
    return tuple(sorted((row[:m] for row in s), reverse=True))


def shape(s):
    return tuple(map(sum, zip(*s)))


def lex(targets, r):
    # Only keep multisets of partitions reachable from a target.
    slots = defaultdict(dict)

    def insert(s):
        p = shape(s)
        if s in slots[p]:
            return
        slots[p][s] = len(slots[p])
        for _, _, w in moves(s):
            insert(key(w))

    for p in sorted(targets):
        insert(balanced(p, r))
    # A bit records that this multiset accepts the given suffix.
    # The coefficient counts suffixes of the given total degree.
    data = {(): {1: {0: 1}}}
    out = {}
    end = {}  # Last use of a child's histogram, for recycling memory.
    todo = sorted(slots, key=lambda p: (sum(p),p))
    for p in todo[1:]:
        for i, a in enumerate(p):
            if i+1 < len(p) and a == p[i+1]:
                continue
            q = p[:i]+(a-1,)+p[i+1:]
            end[q if q[-1] else q[:-1]] = p
    for p in todo[1:]:
        arrows = defaultdict(list)
        for s, j in slots[p].items():
            for _, i, w in moves(s):
                a = key(w)
                q = shape(a)
                arrows[i, q].append((j, slots[q][a]))
        result = defaultdict(Counter)
        for (_, q), edges in arrows.items():
            network = defaultdict(list)
            for j, k in edges:
                network[k].append(1 << (r.bit_length()*j))
            # One field of bit_length(r) bits per parent. Its value is
            # the number of eligible colours, always between 0 and r.
            weights = [sum(network[k]) for k in range(len(slots[q]))]
            for mask, hist in data[q].items():
                b = mask
                total = 0
                while b:
                    i = b & -b
                    total += weights[i.bit_length()-1]
                    b ^= i
                new = [0]*r
                bits = r.bit_length()
                while total:
                    j = ((total & -total).bit_length()-1)//bits
                    count = (total >> (bits*j)) & ((1 << bits)-1)
                    total -= count << (bits*j)
                    for t in range(count):
                        new[t] |= 1 << j
                for t, z in enumerate(new):
                    if not z:
                        break
                    u = result[z]
                    for d, c in hist.items():
                        u[d+t] += c
            if end[q] == p:
                del data[q]
        if p in targets:
            j = slots[p][balanced(p,r)]
            h = Counter()
            for mask, hist in result.items():
                if mask & (1 << j):
                    h.update(hist)
            out[p] = h
        if p in end:
            data[p] = result
    return out


def llt(s):
    r = len(s)

    def cells(q):
        return [(r*(j-i)+c, i) for c, p in enumerate(q)
                for i, a in enumerate(p) for j in range(a)]

    @cache
    def count(q):
        # Put the largest unused label in a removable corner.
        # Inversions involving it have the other content strictly larger.
        if not any(any(a) for a in q):
            return {0: 1}
        ans = Counter()
        for c, i, w in moves(q):
            z = r*(q[c][i]-1-i)+c
            shift = sum(0 < a-z < r for a, _ in cells(w))
            for d, m in count(w).items():
                ans[shift+d] += m
        return ans
    seq = cells(s)
    base = sum(0 < a-z < r and l > i for z, l in seq for a, i in seq)
    h = count(s)
    count.cache_clear()
    assert base == min(h)
    return Counter({j-base: c for j, c in h.items()})


def hook(p):
    return prod(a-j+sum(b > j for b in p[i+1:])
                for i, a in enumerate(p) for j in range(a))


@cache
def pair_energy(first, second):
    q = llt((first, second))
    return sum(i*c for i, c in q.items())


def total_degree(s):
    n = sum(map(sum, s))
    total = 0
    for a, b in combinations(range(len(s)), 2):
        k = sum(s[a]) + sum(s[b])
        spectators = prod(hook(j) for i, j in enumerate(s) if i not in (a, b))
        multiplicity = factorial(n)//(factorial(k)*spectators)
        total += multiplicity*pair_energy(s[a], s[b])
    return total


def gap(p, r, lower):
    s = balanced(p, r)
    assert sum(lower.values()) == factorial(sum(p))//prod(map(hook, s))
    diff = sum(i*c for i, c in lower.items()) - total_degree(s)
    assert diff >= 0
    if not diff:
        # The cumulative difference is nonnegative with this sum.
        return [0]
    ans = []
    full = llt(s)
    assert sum(lower.values()) == sum(full.values())
    for k in range(1+max(max(full), max(lower))):
        ans.append((ans[-1] if ans else 0) + full[k] - lower[k])
    assert min(ans) == ans[-1] == 0
    assert sum(ans) == diff
    return ans


def candidates(p, r):
    n = sum(p)
    s = balanced(p, r)
    length = sum(a > 0 for row in s for a in row)
    for q in partitions(n, p[0]):
        if len(q) > length or len(q) < sum(a > 0 for a in s[0]):
            continue
        if any(a > b for a, b in zip(s[0], q)):
            continue
        if len(q)*p[0] < 2*n:
            # Opposition in this rank reduces the number of boxes.
            continue
        lost = [sum(p[:i+1])-sum(q[:i+1]) for i in range(len(p))]
        if min(lost) < 0:
            continue
        reach = (r-1)*sum(min(a, b) for a, b in zip(p, lost))
        yield q, factorial(n)//hook(q), reach


def main():
    if not __debug__:
        raise RuntimeError("The certificate requires assertions")
    r = 3
    targets = {p for n in range(1, 22) for p in partitions(n, n)}
    assert len(targets) == 3505
    lower = lex(targets, r)
    print("targets", len(targets), "colours", r)
    by_size = Counter()
    tested = 0
    peak = (0,)
    for p in sorted(targets, key=lambda p: (sum(p), p)):
        bounds = gap(p, r, lower[p])
        if max(bounds) == 0:
            continue
        by_size[sum(p)] += 1
        print("partition", p, "max", max(bounds), "sum", sum(bounds))
        if p == (10, 8):
            assert sum(lower[p].values()) == 5145940800
            assert [i for i, v in enumerate(bounds) if v] == [8, 9, 10, 11]
            assert bounds[8:12] == [162, 216, 324, 903]
        for q, dim, end in candidates(p, r):
            tested += 1
            top = max(bounds[:end], default=0)
            assert top < dim, (p, q, dim, end, bounds)
            peak = max(peak, (top, p, q, dim, end))
    print("nonzero by size", sorted(by_size.items()))
    print("candidate tests", tested, "largest tested bound", peak)


if __name__ == "__main__":
    main()
