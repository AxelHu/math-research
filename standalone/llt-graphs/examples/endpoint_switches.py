"""Formal switch expansion checks for endpoint-fusion.tex.

Keep each character at maximum overlap as an algebraically independent
symbol. Use only the one-step character recursion to evaluate every other
character. All arithmetic is exact in the polynomial ring over Z.
"""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, factorial
from sys import argv


@cache
def partitions(size):
    if size == 0:
        return ((),)
    result = []
    for pi in partitions(size-1):
        result.append(pi+((size-1,),))
        for i, group in enumerate(pi):
            result.append(pi[:i]+(group+(size-1,),)+pi[i+1:])
    return tuple(result)


def add(out, term, sign=1, jump=0):
    for (degree, symbols), value in term.items():
        out[degree+jump, symbols] += sign*value


def multiply(left, right):
    result = Counter()
    for (i, a), x in left.items():
        for (j, b), y in right.items():
            result[i+j, tuple(sorted(a+b))] += x*y
    return result


@cache
def character(m, planes, a, b, c, d):
    """m = A+B and a,b,c,d count the active types 00,10,01,11."""
    if b == 0 or c == 0:
        return Counter({(0, ((planes, a, b, c, d),)): 1})
    result = character(m, planes, a+1, b-1, c-1, d+1).copy()
    add(result, character(m, planes+1, a, b-1, c-1, d),
        jump=(a+b+c+d-1)*m+b+c+d-1)
    return result


def mobius(size, m, sites, shifts):
    """Numerator of the color cumulant."""
    result = Counter()
    for pi in partitions(size):
        total = Counter({(0, ()): 1})
        exponent = 0
        for block in pi:
            count = Counter(label for color, label in sites if color in block)
            assert count
            total = multiply(total, character(m, count[4], *(count[i] for i in range(4))))
            exponent += sum(b for u, v, b in shifts if u in block and v in block)
        add(result, total, (-1)**(len(pi)-1)*factorial(len(pi)-1), exponent)
    return result


def direct(size, m, base, shifts, switches, edges):
    result = Counter()
    for bits in product((0, 1), repeat=len(edges)+len(switches)):
        sites = list(base)
        for color, active in zip(switches, bits):
            sites.extend((color, kind) for kind in ((1, 2) if active else (3, 0)))
        extra = tuple(e for e, b in zip(edges, bits[len(switches):]) if b)
        add(result, mobius(size, m, sites, shifts+extra), (-1)**bits.count(0))
    return result


def compress(size, joins):
    labels = list(range(size))
    for i, j in joins:
        labels = [labels[i] if u == labels[j] else u for u in labels]
    values = sorted(set(labels))
    return [values.index(i) for i in labels]


def by_classes(size, m, base, shifts, switches, edges):
    result = Counter()
    ranks = []
    for pi in partitions(len(switches)):
        joins = [(i, j) for i, j, b in edges]
        joins.extend((switches[group[0]], switches[x]) for group in pi for x in group[1:])
        color = compress(size, joins)
        colors = len(set(color))
        beta = len(joins)-size+colors
        assert beta >= 0
        ranks.append(beta)
        sites = [(color[i], kind) for i, kind in base]
        anchors = [color[switches[group[0]]] for group in pi]
        for group in pi:
            for x in group[1:]:
                sites.extend((color[switches[x]], kind) for kind in (3, 0))
        updated = [(color[i], color[j], b) for i, j, b in shifts]
        for t, i in enumerate(anchors):
            updated.extend((i, j, m+int(kind != 0)) for j, kind in sites if kind < 4)
            updated.extend((j, i, 2*(m+1)+len(pi[t])-1) for j in anchors[:t])
            sites.append((i, 4))
        value = mobius(colors, m, sites, updated)
        for _, _, b in edges:
            value = multiply(value, Counter({(i, ()): 1 for i in range(b)}))
        # Restore the original denominator on the contracted cumulant.
        power = beta+size-colors
        value = multiply(value, Counter({(i, ()): (-1)**(power-i)*comb(power, i)
                                         for i in range(power+1)}))
        add(result, value, jump=len(pi)*(m+1))
    return result, max(ranks)


def check(size, switches, edge_pairs, m, sample):
    base = [(i, (i+sample) % 5) for i in range(size)]
    shifts = tuple((i, (i*2+sample) % size, i+1) for i in range(size))
    edges = [(i, j, 1+(i+j) % 2) for i, j in edge_pairs]
    lhs = direct(size, m, base, shifts, switches, edges)
    rhs, beta = by_classes(size, m, base, shifts, switches, edges)
    assert lhs == rhs, (size, switches, edges, lhs-rhs, rhs-lhs)
    augmented = list(edge_pairs)+[(size, i) for i in switches]
    roots = compress(size+1, augmented)
    assert beta == len(augmented)-size-1+len(set(roots))
    return int(beta == 0), sum(c != 0 for c in lhs.values())


def run(limit):
    counts = [0, 0, 0]
    for size in range(1, limit+1):
        vertices = range(size)
        edge_types = list(combinations_with_replacement(vertices, 2))
        graphs = [(), *((e,) for e in edge_types)]
        graphs.extend([((0, i), (0, j)) for i, j in combinations_with_replacement(vertices, 2)])
        if size >= 3:
            graphs.extend([((0, 1), (1, 2)), ((0, 1), (1, 2), (2, 0))])
        for k in range(5):
            for i, switches in enumerate(combinations_with_replacement(vertices, k)):
                all_orders = [switches]
                if len(set(switches)) > 1:
                    all_orders.append(switches[::-1])
                for order in all_orders:
                    for l, graph in enumerate(graphs):
                        ok, support = check(size, order, graph, (i+2*l) % 4, k+l)
                        counts[0] += 1
                        counts[1] += ok
                        counts[2] += support
        print('through', size, 'colors: cases, forests, nonzero terms', *counts, flush=True)


if __name__ == '__main__':
    run(int(argv[1]) if len(argv) > 1 else 3)
