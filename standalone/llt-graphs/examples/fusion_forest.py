"""Direct minimum directed forest statistic on ordinary LR tableaux.

An independent test uses NetworkX's directed branching algorithm.  It does
not perform distance elimination or calculate the vertex corrections.
"""
from collections import Counter
import sys
import networkx as nx
from fusion_characters import charge, interleave, lr_chains, shapes
from fusion_rules import fusion, partitions


def forest(tableau):
    L = interleave(tableau)
    n = (len(L)-1)//2
    m = len(L[0])
    A = {(i, a): sum(L[2*i+1][:a])-sum(L[2*i][:a])
         for i in range(n) for a in range(m+1)}
    B = {(i, a): sum(L[2*i+2][:a])-sum(L[2*i+1][:a])
         for i in range(n) for a in range(m+1)}
    # Contract all terminals to the root. Reverse arcs for NetworkX.
    root = (-1, -1)
    G = nx.DiGraph()
    G.add_node(root)

    def arc(u, v, cost):
        assert cost >= 0
        if u[1] in (0, m):
            return
        v = root if v[1] in (0, m) else v
        if not G.has_edge(v, u) or G[v][u]['weight'] > cost:
            G.add_edge(v, u, weight=cost)

    def edge(high, low):
        arc(high, low, A[high]-A[low])
        arc(low, high, B[high]-B[low])

    for a in range(1, m+1):
        for i in range(n):
            edge((i, a), (i, a-1))
            if i:
                edge((i-1, a-1), (i, a))
    if len(G) == 1:
        return 0
    result = nx.minimum_spanning_arborescence(G)
    assert len(result) == 1+n*(m-1)
    assert not result.in_degree(root)
    return sum(e['weight'] for _, _, e in result.edges(data=True))


def verify(bound=9, rank=5):
    stats = Counter()
    for n in range(bound+1):
        m = min(rank, max(n, 1))
        for P in partitions(n, n):
            if len(P) > m:
                continue
            for a, b in shapes(P):
                small, big = sorted((a, b), key=sum)
                exact = fusion(big, small, m)
                check = Counter()
                for nu in sorted({v for (v, _) in exact}):
                    for t in lr_chains(a, b, nu):
                        d = forest(t)
                        for order in ['letter', 'row', 'back']:
                            assert d == charge(t, order), (order, a, b, t, d)
                        check[nu, d] += 1
                assert exact == check, (a, b, exact, check)
                stats['ordered pairs'] += 1
                stats['graded terms'] += len(check)
                stats['tableaux'] += sum(check.values())
        print(n, dict(stats), flush=True)


if __name__ == '__main__':
    print('NetworkX', nx.__version__)
    verify(*map(int, sys.argv[1:]))
