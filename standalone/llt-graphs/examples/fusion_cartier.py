#!/usr/bin/env python3
"""Small exact checks for the simultaneous fusion theorem (no packages)."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod


def add(dst, src, c=1):
    for k, v in src.items():
        z = dst.get(k, 0) + c * v
        if z:
            dst[k] = z
        else:
            dst.pop(k, None)


def scale(x, y):
    return {k: v*y for k, v in x.items() if v*y}


def conv(f, g):
    out = Counter()
    for a, x in f.items():
        for b, y in g.items():
            out[tuple(i+j for i, j in zip(a, b))] += x*y
    return {k: v for k, v in out.items() if v}


def powerlist(zero, polys):
    r = {zero: 1}
    for f in polys:
        r = conv(r, f)
    return r


def kernel_image(images, tests):
    """Column elimination tracks leading coordinates of the image on ker tests."""
    pivots = {}
    for test, vector in zip(tests, images, strict=True):
        col = {(1, a): c for a, c in test.items()}
        col.update({(0, a): c for a, c in vector.items()})
        while col:
            x = max(col)
            if x not in pivots:
                pivots[x] = scale(col, Fraction(1, col[x]))
                break
            add(col, pivots[x], -col[x])
    return {a: {k: c for (_, k), c in f.items()}
            for (t, a), f in pivots.items() if not t}


def bit(n, j):
    return tuple(int(a == j) for a in range(n))


def sign(p):
    return (-1)**sum(x > y for i, x in enumerate(p) for y in p[i+1:])


class Triangle:
    def __init__(self, m, sym):
        assert not sym or m % 2 == 0
        self.m, self.sym = m, sym
        n = self.n = m//2 if sym else m-1
        self.cells = [(i, s-i) for s in range(2, m+1)
                      for i in range(1, s) if not sym or i <= s-i]
        self.index = {t: j for j, t in enumerate(self.cells)}
        self.zero = (0,)*len(self.cells)
        self.coord = self.inverse()
        self.edges = list(combinations(range(1, n+2), 2))
        self.ws = {e: self.edge_weights(*e) for e in self.edges}

    def pos(self, i, k):
        return self.index[(k, i) if self.sym and i > k else (i, k)]

    def inverse(self):
        coords = []
        for z, (i, k) in enumerate(self.cells):
            h = min(i, k)
            value = {bit(len(self.cells), z): 1}
            for p in permutations(range(h)):
                if p[-1] == h-1:
                    continue
                term = powerlist(self.zero,
                    (coords[self.pos(i-h+1+j, k-h+1+p[j])] for j in range(h)))
                add(value, term, -sign(p))
            if h > 1:
                pole = self.pos(i-1, k-1)
                value = {tuple(v-(j == pole) for j, v in enumerate(a)): c
                         for a, c in value.items()}
            coords.append(value)
        return coords

    def edge_weights(self, a, b):
        if self.sym and b == self.n+1:
            return tuple(int(i >= a) for i, k in self.cells)
        return tuple(int(i >= a and k >= self.m+1-b) for i, k in self.cells)

    @lru_cache(None)
    def heights(self, v):
        return tuple(sum(x*y for x, y in zip(v, self.ws[e])) for e in self.edges)

    def weight(self, mon):
        w = [0]*(self.n if self.sym else self.m)
        for j in mon:
            i, k = self.cells[j]
            w[i-1] += 1
            if self.sym and k <= self.n:
                w[k-1] += 1
            else:
                w[self.m-k] -= 1
        return tuple(w)

    @lru_cache(None)
    def image(self, mon):
        return powerlist(self.zero, (self.coord[j] for j in mon))

    def shear(self, s, x):
        i, k = self.cells[x]
        if (i, k) == (s, self.m-s):
            return [(2, x, 1)]
        left, right = {s: -1}, {self.m-s: 1}
        if self.sym:
            if s != self.n:
                left[self.m-s] = 1
            right = left
        p = [(0, x, 1)]
        if i in left:
            p.append((1, self.pos(i+1, k), left[i]))
        if k in right:
            p.append((1, self.pos(i, k+1), right[k]))
        if i in left and k in right:
            p.append((2, self.pos(i+1, k+1), left[i]*right[k]))
        return p

    @lru_cache(None)
    def gamma(self, mon):
        out = Counter()
        for s in range(1, self.n+1):
            for t in product(*(self.shear(s, j) for j in mon)):
                d = sum(x[0] for x in t)
                out[s-1, d, tuple(sorted(x[1] for x in t))] += prod(x[2] for x in t)
        return {k: v for k, v in out.items() if v}

    def kernel(self, monos, gaps):
        return kernel_image([self.image(x) for x in monos],
            [{k: v for k, v in self.gamma(x).items() if k[1] > gaps[k[0]]} for x in monos])

    def simultaneous(self, B):
        if not B:
            return {}
        bounds = {x: [] for x in B}
        vectors = list(B.values())
        for i in range(len(self.edges)):
            left = set(B)
            vals = {self.heights(x)[i] for f in vectors for x in f}
            for t in sorted(vals):
                allowed = kernel_image(vectors, [
                    {x: c for x, c in f.items() if self.heights(x)[i] > t} for f in vectors])
                for x in left.intersection(allowed):
                    bounds[x].append(t)
                left.difference_update(allowed)
                if not left:
                    break
        table = {}
        for a, d in bounds.items():
            def bad(x):
                return any(t > b for t, b in zip(self.heights(x), d))
            C = kernel_image(vectors, [{x: c for x, c in f.items() if bad(x)} for f in vectors])
            assert a in C
            table[a] = (tuple(d), C[a])
        return table

    def weight_classes(self, d):
        blocks = defaultdict(list)
        for mon in combinations_with_replacement(range(len(self.cells)), d):
            blocks[self.weight(mon)].append(mon)
        return blocks

    def marks(self, P, T):
        ext = P+(0,) if self.sym else P
        gaps = [a-b for a, b in zip(ext, ext[1:])]
        groups = {}
        for a in product(*(range(g+1) for g in gaps)):
            alpha = tuple(sum(a[i:]) for i in range(len(ext)))
            beta = tuple(t-u for t, u in zip(ext, alpha))
            if alpha > beta:
                continue
            r = tuple(min(alpha[i-1]-alpha[j-1], beta[i-1]-beta[j-1]) for i,j in self.edges)
            hit = tuple(k for k, (v, f) in enumerate(T.values()) if all(t <= b for t, b in zip(v,r)))
            groups[alpha] = hit
        return groups

    @lru_cache(None)
    def direction(self, mon, a, b, plus=False):
        """Expand with generic vector parameters independently of the chart."""
        terms = []
        for t in mon:
            i, k = self.cells[t]
            choices = [((0,t),)]
            if self.sym and b == self.n+1:
                if i >= a:
                    choices.append(((1,i),(1,k)))
            elif plus:
                if i >= a and k >= b:
                    choices.append(((1,i),(2,k)))
                if k >= a and i >= b:
                    choices.append(((1,k),(2,i)))
            elif i >= a and k >= self.m+1-b:
                choices.append(((1,i),(2,k)))
            terms.append(choices)
        return Counter(tuple(sorted(sum(p, ()))) for p in product(*terms))

    def direct(self, mon, gaps, alpha, beta):
        rows = {(-1,k): v for k, v in self.gamma(mon).items() if k[1] > gaps[k[0]]}
        roots = [(a,b,False) for a,b in self.edges]
        if self.sym:
            roots += [(a,b,True) for a,b in combinations(range(1,self.n+1),2)]
        for a,b,plus in roots:
            sg = 1 if plus else -1
            t = min(q[a-1]+sg*q[b-1] for q in (alpha,beta))
            if t < len(mon):
                for k,v in self.direction(mon,a,b,plus).items():
                    if len(k)-len(mon) > t:
                        rows[(a,b,plus,k)] = v
        return rows


def coefficients(M, nu, P, d, totals):
    w = tuple(a-b for a,b in zip(P,nu))
    mons = M.weight_classes(d).get(w, [])
    if not mons:
        return
    ext = P+(0,) if M.sym else P
    gaps = tuple(a-b for a,b in zip(ext,ext[1:]))
    B = M.kernel(mons,gaps)
    T = M.simultaneous(B)
    sigs = M.marks(P,T)
    totals['blocks'] += 1
    totals['pivots'] += len(B)
    images = [M.image(x) for x in mons]
    for alpha,hit in sigs.items():
        beta = tuple(a-b for a,b in zip(ext,alpha))
        D = kernel_image(images,[M.direct(x,gaps,alpha,beta) for x in mons])
        assert set(D) == {list(B)[i] for i in hit}, (M.m,M.sym,P,nu,d,alpha,hit,D)
        totals['splits'] += 1
    if not B:
        return
    # Independent check on actual extracted products of the basis in F_3.
    support = {i for f in B.values() for i in f}
    def mod3(c):
        return c.numerator * pow(c.denominator, -1, 3) % 3
    # Group by residues before forming the convolution. Only exponent triples
    # summing to zero modulo three can contribute.
    def grouped(f):
        groups = defaultdict(list)
        for a,c in f.items():
            if mod3(c):
                groups[tuple(i%3 for i in a)].append((a,mod3(c)))
        return dict(groups)
    basis = [grouped(f) for f in B.values()]
    for trio in combinations_with_replacement(basis, 3):
        f,g,h = sorted(trio,key=len)
        terms = Counter()
        for u,ct in f.items():
            for v,dt in g.items():
                key = tuple((-(a+b))%3 for a,b in zip(u,v))
                for (a,s),(b,t),(c,q) in product(ct,dt,h.get(key,())):
                    terms[tuple((i+j+k)//3 for i,j,k in zip(a,b,c))] += s*t*q
        out = {a:c%3 for a,c in terms.items() if c%3}
        assert set(out) <= support
        while out:
            x = max(out)
            assert x in B
            add(out, B[x], -out[x])
            out = {a: mod3(c) for a,c in out.items() if mod3(c)}
        totals['cartier'] += 1


def small():
    for m,sym,stop in [(2,False,4),(2,True,4),(4,False,4),(4,True,5),
                       (5,False,4),(6,True,4),(6,False,3),(8,True,3)]:
        M = Triangle(m,sym)
        totals = Counter()
        for d in range(stop+1):
            for w,monos in M.weight_classes(d).items():
                if len(monos) == 1 and d >= 3 and m >= 5:
                    continue
                for gap in ((1,)*M.n, (2,)*M.n,tuple(i%3 for i in range(M.n))):
                    P = tuple(sum(gap[i:]) for i in range(len(w)))
                    nu = tuple(a-b for a,b in zip(P,w))
                    if min(nu)<0 or any(x<y for x,y in zip(nu,nu[1:])):
                        continue
                    coefficients(M,nu,P,d,totals)
        print('C' if sym else 'A',M.n,'through',stop,dict(totals))


def example():
    M = Triangle(6,True)
    P = (6,4,2)
    B = M.kernel(M.weight_classes(2)[(1,1,0)], (2,2,2))
    T = M.simultaneous(B)
    assert [d for d,f in T.values()] == [
        (0,1,1,1,1,0),(1,1,2,0,1,0),(0,1,2,0,1,0)]
    images = []
    for pairs in [[(1,3),(2,4)],[(1,5),(2,2)],[(1,4),(2,3)]]:
        images.append(dict(M.image(tuple(M.pos(*v) for v in pairs))))
    add(images[0],images[2],-1)
    assert images == [f for d,f in T.values()]
    assert {v:k for k,v in M.marks(P,T).items()} == {
        (): (2,0,0,0),(0,): (1,1,0,0),(0,2): (3,1,0,0),
        (2,): (3,1,1,0),(1,2): (3,2,0,0),(0,1,2): (3,2,1,0)}
    print("C3 example, six selections verified")


if __name__ == '__main__':
    example()
    small()
