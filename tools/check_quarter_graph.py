#!/usr/bin/env python3
"""Optional graph calculation for the appendix to Preprint 218.

Supply the path to the Data.lean file of the signed chart of Preprint 194
if it is not under formal/SliceOscillations/Certified in this checkout.
Only the 310-leaf graph is used. The quarter bound is independent of it.
"""

from argparse import ArgumentParser
from hashlib import sha256
from math import prod
from pathlib import Path
import re


D = 1_610_000
SOURCE = (Path(__file__).resolve().parents[1] / "formal" / "SliceOscillations" /
          "Certified" / "Data.lean")
DIGEST = "74737f17bbb2e850405ac2f0856389b935f478b4d3d4ae69b383654bf90f4086"
CYCLE = [
    69, 133, 202, 280, 41, 107, 177, 248, 12, 83, 151, 221, 298,
    58, 123, 194, 271, 32, 100, 169, 239, 5, 75, 141, 213, 291, 50,
    117, 186, 259, 20, 91, 162, 233, 2, 72, 135, 204, 281, 42, 108,
    178, 251, 14, 85, 155, 227, 308, 66, 129, 198, 275, 35, 103, 173,
    243, 8, 79, 147, 220, 297, 57, 122, 193, 268, 29, 97, 167, 237,
    4, 74, 140, 211, 288, 49, 115, 185, 257, 18, 89, 160, 231, 0,
]


def require(statement, details):
    if not statement:
        raise ValueError(details)


def parse_table(source):
    """Read the preorder traversal. Pass the actual closed range to every leaf."""
    definitions = dict(re.findall(
        r"def (block\d+|chart) : Table :=(.*?)(?=\ndef |\nend )", source, re.S))
    used = set()
    leaves = []

    def block(name, lo, hi):
        require(name not in used, name)
        used.add(name)
        tokens = iter(re.findall(
            r"\.fork\s+\(?(-?\d+)\)?|\.leaf\s+⟨([^⟩]+)⟩|\b(block\d+)\b",
            definitions[name]))

        def walk(a, b):
            cut, fields, subblock = next(tokens)
            if cut:
                t = int(cut)
                require(a < t < b, (a, t, b))
                walk(a, t)
                walk(t, b)
            elif subblock:
                block(subblock, a, b)
            else:
                data = tuple(map(int, fields.split(",")))
                require(len(data) == 7, data)
                leaves.append((a, b, *data))

        walk(lo, hi)
        require(next(tokens, None) is None, name)

    block("chart", -D, D)
    require(set(definitions) == used and len(leaves) == 310, "tree size")
    return leaves


def graph(leaves):
    edges = []
    for i, source in enumerate(leaves):
        lo, hi = source[-2:]
        cursor = lo
        for j, target in enumerate(leaves):
            a, b = max(lo, target[0]), min(hi, target[1])
            if a < b:
                require(a == cursor, ("coverage", i, j, a, cursor))
                edges.append((i, j))
                cursor = b
        require(lo < hi == cursor, ("enclosure", i))
    require(len(edges) == 619, "positive-length edges")
    return edges


def certify(caps, edges):
    period = len(CYCLE)
    require(period == len(set(CYCLE)) == 83, "cycle size")
    require(all(e in edges for e in zip(CYCLE, CYCLE[1:] + CYCLE[:1])), "cycle")
    p = prod(caps[i] for i in CYCLE)
    require(p == 431024522450040081719786159237660997058560000000, "product")
    require(4_000_000**period * p < 14_999_985**period, "strict improvement")
    powers = [m**period for m in caps]
    v = [1]*len(caps)
    base = 1
    for _ in range(len(caps)-1):
        base *= p
        w = [base]*len(caps)
        for i, j in edges:
            w[j] = max(w[j], powers[i]*v[i])
        v = w
    require(min(v) > 0 and max(v) <= 11**period * min(v), "potential range")
    for i, j in edges:
        require(powers[i]*v[i] <= p*v[j], ("potential", i, j))
    return p, v


def compact_weights(chart, edges, product, reference):
    """Keep an optimal path product and length at horizon 93 for each leaf."""
    n = len(chart)
    best = [(1, 0, 1)]*n
    powers = [row[2]**83 for row in chart]
    base = 1
    for _ in range(93):
        base *= product
        update = [(1, 0, base)]*n
        for i, j in edges:
            c, k, u = best[i]
            candidate = powers[i]*u
            if candidate > update[j][2]:
                update[j] = (c*chart[i][2], k+1, candidate)
        best = update
    factor = product**(309-93)
    values = []
    for i, (c, k, u) in enumerate(best):
        require(reference[i] == u*factor, ("compression", i))
        require(u == c**83 * product**(93-k), ("factoring", i))
        values.append((chart[i][-2], c, 93-k))
    require(len({p[0] for p in values}) == n, "distinct lower enclosure endpoints")
    return sorted(values)


def lean_weights(values, depth=1):
    if len(values) == 1:
        _, c, k = values[0]
        return f".datum {c} {k}"
    mid = len(values)//2
    cut = values[mid][0]
    space = "  "*(depth+1)
    lo = lean_weights(values[:mid], depth+1)
    hi = lean_weights(values[mid:], depth+1)
    return f".fork ({cut})\n{space}({lo})\n{space}({hi})"


def lean_data(chart, values):
    # The unit interval [j,j+1] lies in both the target leaf and the source enclosure.
    keys = []
    for i, j in zip(CYCLE[-1:] + CYCLE[:-1], CYCLE):
        a = max(chart[i][-2], chart[j][0])
        require(a < min(chart[i][-1], chart[j][1]), ("key", i, j))
        keys.append(a)
    follow = list(map(str, keys[1:] + keys[:1]))
    lines = [", ".join(follow[k:k+9]) for k in range(0, len(follow), 9)]
    return (
        "import QuarterSlices.Graph\n\n"
        "/-! Generated by tools/check_quarter_graph.py --emit-lean. -/\n\n"
        "namespace QuarterSlices.Graph\n\n"
        "def scores : Scores :=\n  " + lean_weights(values) + "\n\n"
        f"def start : ℤ := {keys[0]}\n\n"
        "def follow : List ℤ :=\n  [" + ",\n   ".join(lines) + "]\n\n"
        "end QuarterSlices.Graph\n"
    )


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("chart", nargs="?", type=Path, default=SOURCE)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--standalone", action="store_true")
    mode.add_argument("--emit-lean", action="store_true")
    args = cli.parse_args()
    raw = args.chart.read_bytes()
    require(sha256(raw).hexdigest() == DIGEST, "expected the signed slope chart of #194")
    chart = parse_table(raw.decode("utf-8"))
    edges = graph(chart)
    p, reference = certify([row[2] for row in chart], edges)
    values = compact_weights(chart, edges, p, reference)
    term = lean_data(chart, values)
    if args.emit_lean:
        print(term, end="")
        return
    if not args.standalone:
        path = Path(__file__).resolve().parents[1] / "formal" / "QuarterSlices" / "GraphData.lean"
        require(path.read_bytes() == term.encode("utf-8"), "Lean graph data bytes")
        print("GraphData.lean agrees byte for byte")
    print("period", len(CYCLE), "product", p)
    print("PASS 619 edges, exact graph growth P^(1/83), prefactor 11")


if __name__ == "__main__":
    main()
