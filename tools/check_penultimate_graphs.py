#!/usr/bin/env python3
"""Reproduce the seven graphs in the proof for even m, preprint 208.

Each row encodes omitted nodes. An exchange adds a missing edge at
the indicated source. The table maps every deletion which preserves
minimum degree to a later graph up to the given permutation. The
single branch marked X has a universal vertex with a six-cycle.
"""
from itertools import combinations


VERTICES = set(range(7))
ROWS = {
    "A": ("01 02 03 04 05 06 12 13 23 45 46 56", 1, 4,
          {0: ("B", "0456231")}),
    "B": ("01 02 03 04 05 12 13 16 23 45 46 56", 2, 4,
          {0: ("C", "0143526"), 1: ("F", "0425316")}),
    "C": ("01 02 03 04 13 15 16 24 25 26 35 46", 5, 6,
          {1: ("D", "2604513"), 2: ("E", "1063524")}),
    "D": ("01 02 03 04 13 14 15 23 25 26 46 56", 5, 0,
          {1: ("F", "0235146"), 2: ("G", "0134526")}),
    "E": ("01 02 03 04 13 15 16 24 25 26 34 56", 5, 0,
          {1: ("F", "0245316"), 2: ("F", "0135426")}),
    "F": ("01 02 03 04 05 12 13 16 24 36 45 56", 6, 0,
          {1: ("X", "")}),
    "G": ("01 02 03 04 05 12 13 14 25 36 46 56", 6, 0, {}),
}


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def edge(i, j):
    require(i != j, "loop")
    return min(i, j), max(i, j)


def graph(key):
    return {edge(int(i), int(j)) for i, j in ROWS[key][0].split()}


def neighbors(edges, v):
    return {a+b-v for a, b in edges if v in (a, b)}


def minimum(edges):
    return min(len(neighbors(edges, v)) for v in VERTICES)


def check_cycle(edges):
    require(neighbors(edges, 0) == VERTICES - {0}, "missing center")
    for v in VERTICES - {0}:
        a, b = neighbors(edges, v) - {0}
        require(edge(a, b) not in edges, "triangle at the last branch")


def main():
    start = {(0, i) for i in range(1, 7)}
    for triangle in ((1, 2, 3), (4, 5, 6)):
        start.update(combinations(triangle, 2))
    require(start == graph("A"), "incorrect starting graph")
    count = small = cycles = 0
    for name, (_, i, j, branches) in ROWS.items():
        edges = graph(name)
        require(len(edges) == 12 and minimum(edges) >= 3, "bad row")
        old = neighbors(edges, i)
        require(len(old) == 3 and j not in old, "bad move")
        used = set()
        for k in old:
            count += 1
            after = edges - {edge(i, k)} | {edge(i, j)}
            if minimum(after) < 3:
                small += 1
                continue
            used.add(k)
            target, permutation = branches[k]
            if target == "X":
                check_cycle(after)
                cycles += 1
                continue
            require(target > name, "non-increasing dependency")
            pi = list(map(int, permutation))
            require(len(pi) == 7 and set(pi) == VERTICES, "bad permutation")
            image = {edge(pi[a], pi[b]) for a, b in graph(target)}
            require(after == image, "relabeling mismatch")
        require(used == branches.keys(), "unused branch")
    require((count, small, cycles) == (21, 11, 1), "branch counts")
    print("7 graphs, 21 deletions, 11 degree failures, 9 relabelings, 1 six-cycle")


if __name__ == "__main__":
    main()
