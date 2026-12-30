"""Independent checks of the marked-tree transfer and its grading shifts.

The first procedure retains lengths of individual truncated modules.
The second computes the Smith presentation of the original polynomial
quotient in each degree. The last check uses formal bivariate symbols.
"""
from collections import Counter
from itertools import product
from chromatic_slice import assignments, smith


def adjacency(tree):
    g = [[] for _ in range(len(tree)+1)]
    for i, j in tree:
        g[i].append(j)
        g[j].append(i)
    return g


def transfer(tree, marked, m, root):
    neighbors = adjacency(tree)

    def visit(node, parent):
        modules = Counter({(m-1 if node in marked else m, 0): 1})
        for child in neighbors[node]:
            if child == parent:
                continue
            out = Counter()
            for (length, shift), count in visit(child, node).items():
                for i in range(length-1):
                    out[m, shift+i] += count
                if length < m:
                    out[m-length, shift+length-1] += count
            new = Counter()
            for (s, a), cs in modules.items():
                for (t, b), ct in out.items():
                    new[min(s, t), a+b] += cs*ct
            modules = new
        return modules

    ranks = Counter()
    for (length, shift), count in visit(root, None).items():
        for i in range(length):
            ranks[shift+i] += count
    return ranks


def in_degree(tree, marks, m, degree, scale):
    n = len(tree)+1
    basis = {w: i for i, w in enumerate(assignments(n, degree, m))}
    columns = []
    if degree >= m-1:
        for v in assignments(n, degree-m+1, m):
            for a in marks:
                if not v[a]:
                    w = list(v)
                    w[a] = m-1
                    columns.append({basis[tuple(w)]: scale})
            for a, b in tree:
                col = {}
                for r in range(m):
                    w = list(v)
                    w[a] += r
                    w[b] += m-1-r
                    if max(w) < m:
                        col[basis[tuple(w)]] = 1
                if col:
                    columns.append(col)
    return smith(len(basis), columns)


def verify(tree, m):
    n = len(tree)+1
    unmarked = transfer(tree, set(), m, 0)
    for flags in product([False, True], repeat=n):
        marks = {i for i, flag in enumerate(flags) if flag}
        target = transfer(tree, marks, m, 0)
        for root in range(1, n):
            assert transfer(tree, marks, m, root) == target
        for d in range((m-1)*n+1):
            assert in_degree(tree, marks, m, d, 1) == (target[d], [])
            ts = [m]*(unmarked[d]-target[d])
            assert in_degree(tree, marks, m, d, m) == (target[d], ts)
    print("All roots, marks and degrees", tree, m)


def path(n):
    return [(i, i+1) for i in range(n-1)]


def symbolic():
    from sympy import symbols, expand
    A, C = symbols("A C")

    def polynomial(n, marks):
        assert 0 in marks
        f, a, e = (0, 1, 0) if n-1 in marks else (1, 0, 0)
        for i in reversed(range(n-1)):
            x = A*f+(A-C)*a
            y = x+e
            f = 0 if i in marks else x
            a, e = y-f, C*a
        return expand(A*a+e)

    diff = polynomial(6, {0,1,3,4}) - polynomial(6, {0,3,4,5})
    assert expand(diff + C**3*(A-1)*(A-C-1)) == 0
    for d in range(1, 16):
        expected = A**(d+1)-(A-1)*C*sum(C**h*A**(d-1-2*h) for h in range((d+1)//2))
        assert expand(polynomial(d+1, {0,d}) - expected) == 0
    print("Symbolic path checks and the specialization coincidence passed.")


if __name__ == "__main__":
    small = [path(n) for n in range(1,5)] + [[(0,1),(0,2),(0,3)]]
    larger = [path(5), [(0,1),(0,2),(0,3),(0,4)], [(0,1),(0,2),(0,3),(3,4)]]
    for tree in small:
        for m in (2,3,4):
            verify(tree, m)
    for tree in larger:
        verify(tree, 3)
    symbolic()
