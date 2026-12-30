"""Verification for Chromatic cohomology and current Lie algebras.

Only the Python standard library and the companion integer Smith code
in chromatic_slice.py are required. No graph atlas or online input.
"""
from itertools import combinations
from functools import lru_cache
from collections import Counter
from chromatic_slice import assignments, smith, differential, predicted, write_matrix
from argparse import ArgumentParser
from pathlib import Path


def partition(v, edges, state):
    labels = list(range(v))
    for k in state:
        i, j = edges[k]
        a, b = labels[i], labels[j]
        labels = [a if h == b else h for h in labels]
    parts = [tuple(i for i, h in enumerate(labels) if h == a) for a in set(labels)]
    return tuple(sorted(parts))


def full_matrix(v, edges, m, i, j):
    parts = {}
    target = {}
    for state in combinations(range(len(edges)), i+1):
        parts[state] = partition(v, edges, state)
        for alpha in assignments(len(parts[state]), j, m):
            target[state, alpha] = len(target)
    cols = []
    for state in combinations(range(len(edges)), i):
        p = partition(v, edges, state)
        images = []
        for k in range(len(edges)):
            if k in state:
                continue
            nxt = tuple(sorted(state + (k,)))
            q = parts[nxt]
            grouped = [[h for h, B in enumerate(p) if B[0] in C] for C in q]
            images.append((nxt, (-1)**nxt.index(k), grouped))
        for alpha in assignments(len(p), j, m):
            out = {}
            for nxt, sign, group in images:
                w = tuple(sum(alpha[h] for h in piece) for piece in group)
                if max(w) < m:
                    out[target[nxt, w]] = sign
            cols.append(out)
    return len(target), cols


def actual(v, edges, m, i, j):
    d, before = full_matrix(v, edges, m, i-1, j)
    last, after = full_matrix(v, edges, m, i, j)
    assert d == len(after)
    for a in before:
        out = Counter()
        for k, s in a.items():
            for b, t in after[k].items():
                out[b] += s*t
        assert not any(out.values())
    free, tor = smith(d, before)
    rank = last - smith(last, after)[0]
    return free-rank, tor


def all_j(v, edges, m, i):
    free, tor = [], []
    for j in range(v*(m-1)+1):
        f, t = actual(v, edges, m, i, j)
        if f: free.append((j, f))
        if t:
            assert set(t)=={m}, (i, j, t)
            tor.append((j, len(t)))
    return free, tor


def good_states(v, edges):
    """Discard both branches when some path of larger edges closes a circuit."""
    levels = [[] for _ in range(v)]

    def visit(k, state, labels):
        if k < 0:
            s = tuple(reversed(state))
            levels[len(s)].append((s, partition(v, edges, s)))
            return
        i, j = edges[k]
        if labels[i] == labels[j]:
            return
        visit(k-1, state, labels)
        merged = [labels[i] if t == labels[j] else t for t in labels]
        visit(k-1, state+(k,), merged)

    visit(len(edges)-1, (), list(range(v)))
    return levels


def incidences(source, target):
    idx = {s: i for i, (s, p) in enumerate(source)}
    by_state = [[] for _ in source]
    for a, (t, q) in enumerate(target):
        for r in range(len(t)):
            b = idx[t[:r]+t[r+1:]]
            p = source[b][1]
            group = tuple(tuple(h for h, block in enumerate(p) if block[0] in union)
                          for union in q)
            by_state[b].append((a, group, (-1)**r))
    return by_state


@lru_cache(None)
def labels(m, c, j):
    return {w: i for i, w in enumerate(assignments(c, j, m))}


@lru_cache(None)
def transport(group, m, j):
    target = labels(m, len(group), j)
    result = []
    for w in labels(m, len(group)+1, j):
        image = tuple(sum(w[h] for h in g) for g in group)
        result.append(target.get(image))
    return result


def nbc_matrix(v, m, i, j, levels, steps):
    c = v-i
    width = len(labels(m, c, j))
    q = len(labels(m, c-1, j))
    cols = []
    for edges in steps[i]:
        part = [dict() for _ in range(width)]
        for a, group, sign in edges:
            for ix, d in enumerate(transport(group, m, j)):
                if d is not None:
                    part[ix][d+a*q] = sign
        cols += part
    return len(levels[i+1])*q, cols


def nbc_table(n, edges, m, verbose=False):
    levels = good_states(n, edges)
    print("NBC levels", list(map(len, levels)))
    steps = [incidences(levels[i], levels[i+1]) for i in range(n-1)]
    out = {}
    for j in range((m-1)*n+1):
        prev, tors, old = 0, [], []
        for i in range(n):
            dim = len(levels[i])*len(labels(m, n-i, j))
            if i < n-1:
                h, cols = nbc_matrix(n, m, i, j, levels, steps)
                assert dim == len(cols)
                for a in old:
                    total = Counter()
                    for k, s in a.items():
                        for l, t in cols[k].items():
                            total[l] += s*t
                    assert not any(total.values())
                f, new = smith(h, cols)
                rank = h-f
            else:
                rank, new, cols = 0, [], []
            free = dim-prev-rank
            assert free >= 0
            if verbose and dim:
                print('NBC', i, j, dim, rank, free, dict(Counter(tors)))
            if free or tors:
                out[i, j] = free, tuple(tors)
            prev, tors, old = rank, new, cols
    return out


def cubical_checks():
    tri = [(0,1), (0,2), (1,2)]
    pendant = tri + [(0,3)]
    spaced = tri + [(2,3), (3,4), (3,5), (4,5)]
    wedge = tri + [(2,3), (2,4), (3,4), (2,5)]
    for m in (2, 3, 4, 5):
        free, tor = all_j(4, pendant, m, 1)
        assert sum(f for j, f in free) == (m-1)**2
        assert tor == [(m+j, 1) for j in range(1, m)]
        print("pendant triangle", m, free, tor)
    g1 = all_j(6, spaced, 3, 2)
    g2 = all_j(6, wedge, 3, 2)
    assert g1 == ([(3, 1), (4, 2)], [(5, 2), (6, 1)])
    assert g2 == ([(3, 1), (4, 2), (5, 1)], [(5, 1), (6, 1)])
    print("two triangles separate", g1)
    print("two triangles touching", g2)


def girth_four(directory):
    circle = [(0,1), (1,2), (2,3), (0,3)]
    ranks = []
    for j in range(9):
        h, cols = differential(4, circle, 3, j)
        f, ts = smith(h, cols)
        assert not ts
        ranks.append(h-f)
    assert ranks == [1, 4, 10, 16, 17, 11, 4, 0, 0]
    print("square", ranks)
    for s in range(5, 12, 2):
        edges = []
        for i in range(s):
            edges.extend([(i, (i+1)%s), (i, s+(i-1)%s), (i, s+(i+1)%s), (s+i, 2*s)])
        edges = sorted(tuple(sorted(e)) for e in edges)
        v = 2*s+1
        h, cols = differential(v, edges, 3, 2*v-3)
        if s == 5 and directory is not None:
            write_matrix(directory, "mycielski-5", h, cols)
        f, ts = smith(h, cols)
        assert (f, ts) == (2*s, [2])
        print("Mycielski", s, v, h, len(cols), f, ts)


def check_connectivity(edges):
    degrees = sorted(sum(v in e for e in edges) for v in range(7))
    assert degrees == [3,3,3,4,4,4,5]
    for k in range(3):
        for removed in combinations(range(7), k):
            keep = [e for e in edges if not any(x in e for x in removed)]
            assert len(partition(7, keep, range(len(keep)))) == k+1


def expected_table():
    # i, j, free rank, number of elementary factors of order 3.
    rows = [
        (5,1,10,0), (4,2,19,0), (5,2,10,0), (3,3,3,0), (4,3,36,0), (5,3,0,10),
        (3,4,36,0), (4,4,27,19), (2,5,3,0), (3,5,66,3), (4,5,10,17),
        (2,6,31,0), (3,6,50,33), (2,7,70,3), (3,7,17,14), (1,8,12,0),
        (2,8,56,25), (1,9,43,0), (2,9,14,9), (1,10,41,8), (0,11,8,0),
        (1,11,9,6), (0,12,15,0), (0,13,7,0), (0,14,1,0)
    ]
    result = {(i, j): (free, (3,)*r) for i, j, free, r in rows}
    result[1, 11] = 9, (3,)*5 + (6,)
    return result


def separation(directory):
    first = [(0,1),(0,3),(0,4),(1,2),(1,4),(1,5),(1,6),
             (2,3),(2,5),(2,6),(3,4),(4,5),(5,6)]
    second = [(0,1),(0,5),(0,6),(1,2),(1,5),(1,6),(2,3),
              (2,4),(2,5),(2,6),(3,4),(3,5),(4,6)]
    for name, edges in [('G', first), ('H', second)]:
        check_connectivity(edges)
        print("graph", name, "missing", sorted(set(combinations(range(7),2))-set(edges)))
        assert nbc_table(7, edges, 3, True) == expected_table()
        assert nbc_table(7, list(reversed(edges)), 3) == expected_table()
        for m in [4,5,6,7,8]:
            h, cols = differential(7, edges, m, 5*(m-1)+1)
            if m <= 6 and directory is not None:
                write_matrix(directory, "pair-"+name+"-"+str(m), h, cols)
            f, ts = smith(h, cols)
            assert (f, ts) == predicted(7, edges, m)[0]
            assert f == 9
            if name == 'H':
                assert ts == [m]*7
            elif m % 2:
                assert ts == [m]*6 + [2*m]
            else:
                assert ts == [2]*4 + [m]*7
            print(name, m, h, len(cols), "units", h-f-len(ts), "other", ts, "free", f)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--matrices", type=Path)
    directory = parser.parse_args().matrices
    cubical_checks()
    girth_four(directory)
    separation(directory)
    print("All cubical and subset tests passed.")
