"""Exact small-degree check for the two tableau series.

No Hilbert-scheme or alternant-ideal input is used on the linear algebra side.
The point with the least multiplicity is placed at the origin. All ranks and
all rational-function comparisons are over Q. Standard library only.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, gcd


@lru_cache(None)
def compositions(d, n):
    if n == 1:
        return ((d,),)
    return tuple((i,) + rest for i in range(d+1)
                 for rest in compositions(d-i, n-1))


def primitive(v):
    g = gcd(*v.values())
    if g > 1:
        return {j: a//g for j, a in v.items()}
    return v


def insert(rows, vector):
    """Integer sparse row echelon reduction, clearing denominators."""
    v = vector
    while v:
        j = max(v)
        if j not in rows:
            rows[j] = primitive(v)
            return
        w = rows[j]
        d = gcd(v[j], w[j])
        a, b = w[j]//d, v[j]//d
        new = {k: a*x for k, x in v.items()}
        for k, x in w.items():
            new[k] = new.get(k, 0) - b*x
            if not new[k]:
                del new[k]
        v = primitive(new)


def kernel(cols, equations):
    pivots = {}
    for row in equations:
        insert(pivots, row)
    order = sorted(pivots)
    vectors = []
    for k in range(len(cols)):
        if k in pivots:
            continue
        v = {k: 1}
        for j in order:
            row = pivots[j]
            s = sum(row.get(i, 0)*x for i, x in v.items())
            if s:
                g = gcd(s, row[j])
                if row[j]//g != 1:
                    v = {i: x*(row[j]//g) for i, x in v.items()}
                v[j] = -s//g
        vectors.append({cols[i]: x for i, x in v.items()})
    return vectors


def merge(v, i, j, drop):
    w = list(v)
    w[j] += v[i] - drop
    w[i] = 0
    return tuple(w)


def component(weights, xdeg, ydeg):
    """Translate point 0 to the origin, expand at each remaining diagonal."""
    n = len(weights)-1
    cols = [(x,y) for x,y in product(compositions(xdeg,n), compositions(ydeg,n))
            if all(x[i]+y[i] >= weights[0] for i in range(n))]
    rows = {}
    for i,j in combinations(range(n),2):
        h = min(weights[i+1], weights[j+1])
        for k, (x,y) in enumerate(cols):
            for u in range(min(x[i]+1, h)):
                for v in range(min(y[i]+1, h-u)):
                    key = i,j,u,v,merge(x,i,j,u),merge(y,i,j,v)
                    rows.setdefault(key, {})[k] = comb(x[i],u)*comb(y[i],v)
    return kernel(cols, rows.values())


def shift(f, index, axis):
    out = {}
    for m,c in f.items():
        pair = list(m)
        e = list(m[axis])
        e[index] += 1
        pair[axis] = tuple(e)
        out[tuple(pair)] = c
    return out


def direct(weights, limit):
    assert list(weights) == sorted(weights)
    H, F, previous = {}, {}, {}
    for degree in range(limit+1):
        current = {}
        for x in range(degree,-1,-1):
            y = degree-x
            if x < y:
                H[x,y] = H[y,x]
                F[x,y] = F[y,x]
                current[x,y] = [{(v,u): c for (u,v),c in f.items()}
                                for f in current[y,x]]
                continue
            vectors = component(weights, x, y)
            sub = {}
            for axis, pair in enumerate([(x-1,y), (x,y-1)]):
                for f in previous.get(pair, []):
                    for i in range(len(weights)-1):
                        insert(sub, shift(f,i,axis))
            H[x,y] = len(vectors)
            F[x,y] = len(vectors) - len(sub)
            assert F[x,y] >= 0
            current[x,y] = vectors
        previous = current
    return H, F


def tableaux(n, path=()):
    """Weights are pairs (t-degree, q-degree)."""
    if len(path) == n:
        yield path
        return
    choices = {(0,0)}
    for r,c in path:
        choices.update([(r+1,c), (r,c+1)])
    for r,c in sorted(choices-set(path)):
        if r and (r-1,c) not in path:
            continue
        if c and (r,c-1) not in path:
            continue
        yield from tableaux(n, path+((r,c),))


def factors(path, generator):
    """Terms 1-t^i q^j, with signed multiplicity, from Turner's definition."""
    count = defaultdict(int)
    if not generator:
        # Remove the free coordinates of the translated point.
        count[1,0] = count[0,1] = 1-len(path)
    for i, (r,c) in enumerate(path):
        if i:
            count[-r,-c] -= 1
            if generator:
                u,v = path[i-1]
                count[u+1-r,v+1-c] -= 1
        for u,v in path[:i]:
            a,b = u-r, v-c
            count[a,b] += 1
            count[a+1,b+1] += 1
            count[a+1,b] -= 1
            count[a,b+1] -= 1
    return [(i,j,m) for (i,j),m in count.items() if (i or j) and m]


def series(weights, limit, ratio, generator):
    """Expand the rational sum at t=ratio*s, q=s over the rationals."""
    answer = defaultdict(int)
    for path in tableaux(len(weights)):
        x = sum(u*d for (u,_),d in zip(path, reversed(weights)))
        y = sum(v*d for (_,v),d in zip(path, reversed(weights)))
        power = x+y
        scalar = Q(ratio)**x
        poly = []
        for i,j,m in factors(path,generator):
            step = i+j
            c = Q(ratio)**i
            if step < 0:
                power += m*step
                scalar *= (-c)**m
                c,step = 1/c,-step
            if step:
                poly.append((step,c,m))
            else:
                scalar *= (1-c)**m
        if power > limit:
            continue
        values = [scalar]+[0]*(limit-power)
        for step,c,m in poly:
            for _ in range(abs(m)):
                if m > 0:
                    for k in range(len(values)-1,step-1,-1):
                        values[k] -= c*values[k-step]
                else:
                    for k in range(step,len(values)):
                        values[k] += c*values[k-step]
        for k,value in enumerate(values):
            answer[power+k] += value
    return answer


def check(weights, limit):
    H,F = direct(weights, limit)
    # Check several exact slopes through the indicated total degree.
    # This is a finite check, not a proof of the identities.
    for ratio in range(2,limit+3):
        for generator, data in [(False,H),(True,F)]:
            got = series(weights,limit,ratio,generator)
            expected = defaultdict(int)
            for (x,y),w in data.items():
                expected[x+y] += w*ratio**x
            for d in sorted(set(got)|set(expected)):
                assert got[d] == expected[d], (weights,generator,ratio,d,got[d],expected[d])
    print(weights, 'through', limit, 'dimension sum', sum(H.values()),
          'generator sum', sum(F.values()), flush=True)


if __name__ == '__main__':
    for weights, degree in [
        ((1,3),6), ((0,2,2),7), ((1,3,3),8),
        ((1,1,1,1),7), ((1,2,2,2),9),
        ((2,3,3,3),10), ((1,2,2,2,2),10)
    ]:
        check(weights, degree)
