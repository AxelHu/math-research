"""A positive Schur algorithm for the extremal component via MV path labels."""
from collections import Counter
from functools import cache


def sorting_path(order):
    """Record all crossings on a reduced path through the specified order."""
    n = len(order)
    indices = list(range(n))
    word, roots = [], []
    for target in (order, reversed(range(n))):
        for start, b in enumerate(target):
            j = indices.index(b)
            while j > start:
                a = indices[j-1]
                assert a < b
                roots.append((a, b))
                word.append(j-1)
                indices[j-1], indices[j] = b, a
                j -= 1
    assert len(roots) == n*(n-1)//2
    return tuple(word), tuple(roots)


@cache
def lead(word, i):
    """Move a left descent i to the front. All indices here start at zero."""
    j = word[0]
    if i == j:
        return word, ()
    tail, inside = lead(word[1:], i)
    moves = tuple((p+1, d) for p, d in inside)
    if abs(i-j) > 1:
        return (i, j)+tail[1:], moves+((0, 2),)
    # Two neighboring left descents admit a common three-term prefix.
    rest, inside = lead(tail[1:], j)
    moves += tuple((p+2, d) for p, d in inside)
    return (i, j, i)+rest[1:], moves+((0, 3),)


def act(labels, moves):
    x = list(labels)
    for i, size in moves:
        if size == 2:
            x[i], x[i+1] = x[i+1], x[i]
        else:
            a, b, c = x[i:i+3]
            p = min(a, c)
            x[i:i+3] = (b+c-p, p, a+b-p)
    return x


def compositions(total, size):
    if size == 0:
        if total == 0:
            yield ()
    elif size == 1:
        yield (total,)
    else:
        for a in range(total+1):
            for more in compositions(total-a, size-1):
                yield (a,)+more


def candidates(beta, out, m):
    """Enumerate forward flows by increasing source, pruning by dominance."""
    n = len(beta)
    used = [0]*n
    labels, nu = {}, []

    def walk(i, left, bound):
        if i == n:
            assert left == 0
            yield tuple(w for w in nu if w), labels.copy()
            return
        base = beta[i]-used[i]
        limit = min(left, bound) if i < m else 0
        for part in range(max(0, base), limit+1):
            if part*(n-i) < left:
                continue
            for values in compositions(part-base, len(out[i])):
                nu.append(part)
                for j, value in zip(out[i], values):
                    labels[i, j] = value
                    used[j] += value
                yield from walk(i+1, left-part, part)
                nu.pop()
                for j, value in zip(out[i], values):
                    used[j] -= value
    yield from walk(0, sum(beta), sum(beta))


def common_order(beta, order, m):
    n = len(beta)
    rank = {a: i for i, a in enumerate(order)}
    word, roots = sorting_path(order)
    out = [[j for j in range(i+1, n) if rank[i] > rank[j]] for i in range(n)]
    for nu, values in candidates(beta, out, m):
        padded = nu+(0,)*(n-len(nu))
        labels = tuple(values.get(root, 0) for root in roots)
        for i in range(n-1):
            moves = lead(word, i)[1]
            if act(labels, moves)[0] > padded[i]-padded[i+1]:
                break
        else:
            yield nu, labels


def grid(pieces, m=None):
    """Schur coefficients. All input partitions are in row notation."""
    for x, y in zip(pieces, pieces[1:]):
        if len(x) < len(y) or any(a < b for a, b in zip(x, y)):
            return Counter()
    slots = [(c, i) for c, q in enumerate(pieces) for i in range(len(q))]
    order = sorted(range(len(slots)), key=lambda a: slots[a][::-1])
    beta = tuple(pieces[c][i] for c, i in slots)
    if m is None:
        m = len(beta)
    return Counter(nu for nu, _ in common_order(beta, order, m))


def intervals(partition, r):
    first = 0
    for i in range(1, len(partition)):
        if not partition[i-1] % r >= partition[i] % r > 0:
            yield first, i
            first = i
    if partition:
        yield first, len(partition)


def least_alphabet(partition, r):
    p = tuple(x for x in partition if x)
    full = sum(x >= r for x in p)
    if len(p) == full:
        return full*r
    start, _ = list(intervals(p, r))[-1]
    return max(full*r, start*r+sum(x % r for x in p[start:]))


def balanced_top(partition, r, m=None):
    if r < 1 or any(x < 0 for x in partition) or any(
            a < b for a, b in zip(partition, partition[1:])):
        raise ValueError("Expected a partition and a positive number of colors")
    if m is not None and least_alphabet(partition, r) > m:
        return Counter()
    stops = {end for _, end in intervals(partition, r)}

    def walk(i, height, nu):
        if i == len(partition):
            assert height == 0
            yield tuple(a for a in nu if a)
            return
        q, rem = divmod(partition[i], r)
        for c in range(max(0, rem-height), r+1):
            new_height = height+c-rem
            if i+1 in stops and new_height:
                break
            if nu and nu[-1] < q+(c > 0):
                break
            if m is not None and (r*i+(r if q else c) > m) and (q or c):
                break
            yield from walk(i+1, new_height, nu+(q+1,)*c+(q,)*(r-c))

    return Counter(walk(0, 0, ()))


if __name__ == '__main__':
    from truncated_characters import split
    for p, r in (((3, 2, 1), 2), ((5, 3, 1), 3),
                 ((4, 3, 2, 1), 3), ((5, 4, 3, 2, 1), 4)):
        print(p, r, split(p, r), grid(split(p, r)))
