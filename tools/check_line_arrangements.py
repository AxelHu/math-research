#!/usr/bin/env python3
"""Small independent checks for the line-arrangement cutoff.

For five and seven vertices, enumerate all graphs satisfying the degree
conditions, then remove a graph whenever both possible exchanges fail.
With no free variables, first exclude a single prescribed matching star.
An empty final set means no nonempty admissible family can avoid that star.
No test uses the two-vertex induction in the paper. Also compare the
coefficient and recurrence formulas for the two small lengths and three multiplicities.
"""

from collections import deque
from itertools import combinations
from math import comb


def check(n, free):
    # For n <= 7, d_i <= n-1 forces a_i <= 1. Permutations of the vertices
    # carry any given set of 'free' nonempty vertices to the first ones.
    edges = list(combinations(range(n), 2))
    bits = {pair: 1 << i for i, pair in enumerate(edges)}
    incident = [[] for _ in range(n)]
    for (i, j), bit in bits.items():
        incident[i].append(bit)
        incident[j].append(bit)
    stars = [sum(row) for row in incident]
    min_degrees = [5 if i < free else 2 for i in range(n)]
    edge_count = 3 * (n - 1) // 2 + free

    available = set()
    for selection in combinations(bits.values(), edge_count):
        graph = sum(selection)
        if all((graph & star).bit_count() >= minimum
               for star, minimum in zip(stars, min_degrees)):
            available.add(graph)
    initial = len(available)
    if free == 0:
        matching = sum(bits[i, i + 1] for i in range(1, n, 2))
        available.remove(stars[0] | matching)

    def exchanges(graph):
        for i in range(free, n):
            neighbors = graph & stars[i]
            if neighbors.bit_count() != 2:
                continue
            first = neighbors & -neighbors
            second = neighbors ^ first
            for target in incident[i]:
                if not (target & graph):
                    yield (graph ^ first ^ target, graph ^ second ^ target)

    # The three graphs of an exchange use the same set of candidate
    # neighbours. When one disappears, any sole survivor must disappear.
    queue = deque(graph for graph in available
                  if any(a not in available and b not in available
                         for a, b in exchanges(graph)))
    while queue:
        graph = queue.popleft()
        if graph not in available:
            continue
        available.remove(graph)
        for a, b in exchanges(graph):
            if (a in available) != (b in available):
                queue.append(a if a in available else b)
    print(f"vertices {n}  nonempty {free}  initial {initial}  remaining {len(available)}")
    if available:
        raise ValueError("exchange test failed")


def binomial(n, k):
    if n < 0:
        return (-1)**k * comb(k - n - 1, k)
    return comb(n, k)


def check_length(e, expected, expected_layers=None):
    genus = (e - 1) * (e - 2) // 2
    b = e * (e - 4)
    u = (b + 1) // 2
    c = 2 * u - genus
    fib = [0, 1]
    while len(fib) <= 2 * u + 1:
        fib.append(fib[-1] + fib[-2])

    layers = []
    for q in range(u + 1):
        value = sum((2**i) * comb(genus, i) * binomial(b - genus - q, q - i)
                    for i in range(q + 1))
        layers.append(value)
    layers.append(1)

    if expected_layers is not None and layers != expected_layers:
        raise ValueError(f"layer table for e={e}")

    recurrence = 1 + comb(genus, u)
    recurrence += sum(comb(genus, i) * fib[2 * (u - i)] for i in range(u))
    short = 1 + comb(genus, u)
    short += sum(comb(genus, u + i) * fib[2 * i] for i in range(1, genus - u + 1))
    main_term = fib[c] if genus % 2 == 0 else fib[c - 1] + fib[c + 1]
    short += 5**(genus // 2) * main_term

    if not (sum(layers) == recurrence == short == expected):
        raise ValueError(f"inconsistent length for e={e}")
    print(f"degree {e}  last layer {u + 1}  length {short}")


def main():
    for n in (3, 5, 7):
        max_free = n - 3 if n == 7 else 0
        for free in range(max_free + 1):
            check(n, free)
    check_length(5, 62, [1, 10, 30, 20, 1])
    check_length(7, 2267902, [1, 35, 546, 4991, 29540, 117936, 320320,
                              580865, 666645, 430255, 115402, 1365, 1])
    check_length(9, 15771484507251)
    check_length(11, 18790235519409189638234)
    check_length(13, 3836033877334557473659516284172944)


if __name__ == "__main__":
    main()
