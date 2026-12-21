#!/usr/bin/env python3
"""Exact small certificates for the Cayley XOR paper.

Only the Python standard library is used. Matrix entries are encoded as
residues, and phases as exponents modulo 2m. The binary linear systems in the second
part verify the optimal local Pauli resource counts.
"""

from itertools import combinations, product
from math import comb


def klein(x, y):
    return x ^ y


def abelian(x, y):
    return (x + y) % 4 + ((x ^ y) & 4)


def dihedral(x, y):
    signed = -y if x >= 4 else y
    return (x + signed) % 4 + ((x ^ y) & 4)


def quaternion(x, y):
    # Indices 0,1,2,3 are 1,i,j,k. Adding 4 negates an element.
    i, j = x % 4, y % 4
    negate = bool((x ^ y) & 4)
    if i and j and (i == j or (i - j) % 3 == 1):
        negate = not negate
    return (i ^ j) + 4 * negate


def alternating(x, y):
    # V_4 semidirect C_3 with a generator cycling 1,2,3.
    v = y % 4
    for _ in range(x // 4):
        v = (0, 2, 3, 1)[v]
    return ((x % 4) ^ v) + 4 * ((x // 4 + y // 4) % 3)


# Each row lists group size, multiplication, players and (f,h) masks.
# Bit s, with bit 0 least significant, gives the value at question s.
BINARY = {
    "C2^3": (
        8,
        klein,
        range(6),
        [
            (0x14, 0x06),
            (0x28, 0x22),
            (0x50, 0x14),
            (0x24, 0x06),
            (0x60, 0x14),
            (0x18, 0x22),
        ],
    ),
    "C4 x C2": (
        8,
        abelian,
        range(7),
        [
            (0x0A, 0x08),
            (0x2E, 0x22),
            (0x0A, 0x04),
            (0x84, 0x0C),
            (0xA2, 0xA0),
            (0xA0, 0x22),
            (0x2C, 0xA0),
        ],
    ),
    "D8": (
        8,
        dihedral,
        range(6),
        [
            (0x52, 0x50),
            (0x60, 0x22),
            (0x38, 0x50),
            (0x78, 0x18),
            (0x12, 0x18),
            (0x0A, 0x22),
        ],
    ),
    "Q8": (
        8,
        quaternion,
        range(6),
        [
            (0x08, 0x88),
            (0x82, 0x84),
            (0x96, 0x06),
            (0x14, 0x0A),
            (0x08, 0x88),
            (0x14, 0x0C),
        ],
    ),
    "A4": (
        12,
        alternating,
        (0, 7, 8, 9, 11),
        [
            (0xF6C, 0x0CA),
            (0x350, 0xC6A),
            (0x21E, 0xCA0),
            (0xD72, 0xCF6),
            (0x14E, 0x056),
        ],
    ),
}


def questions(n, mul, players):
    return [
        tuple(mul(g, a) if odd else g for a in players)
        for odd in (False, True)
        for g in range(n)
    ]


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def verify(name, n, mul, players, m, f, h):
    """Check the identity, then apply each joint reflection on the state."""
    G = range(n)
    assert all(mul(x, 0) == mul(0, x) == x for x in G)
    assert all(sorted(mul(x, y) for y in G) == list(G) for x in G)
    assert all(mul(x, mul(y, z)) == mul(mul(x, y), z) for x, y, z in product(G, repeat=3))
    rows = questions(n, mul, players)
    F = [tuple(fi[s] for fi, s in zip(f, row)) for row in rows]
    H = [tuple(hi[s] for hi, s in zip(h, row)) for row in rows]
    diag = [dot(u, v) for u, v in zip(F, H)]
    if m == 2:
        w = [d % 2 for d in diag]
    else:
        w = [0, 0, 0, 0, 1, -1, -1, 1]
    assert (sum(t * t for t in w[:n]) - sum(t * t for t in w[n:])) % (2 * m) == m
    assert all(
        (dot(u, v) - w[x] * w[y]) % m == 0 for x, u in enumerate(F) for y, v in enumerate(H)
    )
    U = {(0,) * len(players)}
    for v in F:
        U = {tuple((x + k * y) % m for x, y in zip(u, v)) for u in U for k in range(m)}
    anchor = H[w.index(1)]
    state = {u: (dot(anchor, u) ** 2) % (2 * m) for u in U}
    signs = []
    for x, row in enumerate(rows):
        transformed = {}
        for u, phase in state.items():
            image = tuple((v - t) % m for v, t in zip(F[x], u))
            shift = sum(h[j][s] * (f[j][s] - 2 * u[j]) for j, s in enumerate(row))
            transformed[image] = (phase + shift) % (2 * m)
        relative = {(transformed[u] - phase) % (2 * m) for u, phase in state.items()}
        assert relative == {(diag[x] - w[x] ** 2) % (2 * m)}
        assert relative <= {0, m}
        signs.append(int(m in relative))
    assert sum(signs) % 2 == 1
    # Check that flips at the chosen players can give the requested pattern.
    edges = [(g, n + b) for g, b in product(G, repeat=2) if g in [mul(b, a) for a in players]]
    reached = {0}
    for _ in range(2 * n):
        for x, y in edges:
            if x in reached or y in reached:
                reached.update((x, y))
    assert len(reached) == 2 * n
    negative = [i for i, b in enumerate(signs) if b]
    print(f"{name}: m={m}, {len(players)} players, |U|={len(U)}, negative rows {negative}")


def check_strategies():
    verify("V4", 4, klein, range(4), 4, [(0, 1, 0, -1)] * 4, [(0, 0, 1, -1)] * 4)
    for name, (n, mul, players, masks) in BINARY.items():
        assert len(masks) == len(players)
        f = [tuple((x >> s) & 1 for s in range(n)) for x, _ in masks]
        h = [tuple((y >> s) & 1 for s in range(n)) for _, y in masks]
        verify(name, n, mul, players, 2, f, h)


# Low ranks on C4 x C2 and Q8. A local alternating matrix is stored as its
# upper triangle on the seven nonidentity questions, hence 21 bits.
PAIRS = tuple(combinations(range(1, 8), 2))
BLOCK = (1 << len(PAIRS)) - 1


def local_forms():
    """All forms of rank at most two, including the zero form."""
    forms = set()
    for x, z in product(range(0, 256, 2), repeat=2):
        mask = 0
        for bit, (s, t) in enumerate(PAIRS):
            parity = ((x >> s) & (z >> t)) ^ ((x >> t) & (z >> s))
            mask |= (parity & 1) << bit
        forms.add(mask)
    assert len(forms) == 2668
    return forms


def equations(n, mul, players):
    rows = questions(n, mul, players)
    pairs = {p: i for i, p in enumerate(combinations(range(1, n), 2))}

    def variable(j, s, t):
        if s == t or not s or not t:
            return 0
        bit = pairs[min(s, t), max(s, t)]
        return 1 << (j * len(pairs) + bit)

    # Every pair of clause operators commutes.
    for x, y in combinations(rows, 2):
        yield sum(variable(j, s, t) for j, (s, t) in enumerate(zip(x, y))), 0

    # Sorting all positive clauses then all inverse negative clauses
    # into local question order must incur an odd number of minus signs.
    mask = 0
    for j, col in enumerate(zip(*rows)):
        for s, t in combinations(col, 2):
            if s > t:
                mask ^= variable(j, s, t)
    yield mask, 1


def affine_space(n, mul, players):
    """Solve the binary affine equations by descending pivot elimination."""
    pivots = {}
    for row, rhs in equations(n, mul, players):
        while row:
            j = row.bit_length() - 1
            if j not in pivots:
                pivots[j] = row, rhs
                break
            old, bit = pivots[j]
            row ^= old
            rhs ^= bit
        if not row and rhs:
            return None, []

    def solution(v, homogeneous):
        for j in sorted(pivots):
            row, rhs = pivots[j]
            parity = (row & v).bit_count() & 1
            v |= (parity ^ (0 if homogeneous else rhs)) << j
        return v

    basis = [
        solution(1 << i, True)
        for i in range(len(players) * comb(n - 1, 2))
        if i not in pivots
    ]
    return solution(0, False), basis


def intersect_block(offsets, basis, position, allowed):
    """Keep a union of cosets of a common space, zero on earlier blocks."""
    shift = position * len(PAIRS)
    pivots = {}
    kernel = []
    for v in basis:
        while (v >> shift) & BLOCK:
            j = ((v >> shift) & BLOCK).bit_length() - 1
            if j not in pivots:
                pivots[j] = v
                break
            v ^= pivots[j]
        if not ((v >> shift) & BLOCK):
            kernel.append(v)

    def reduce(mask):
        correction = 0
        for j in sorted(pivots, reverse=True):
            if (mask >> j) & 1:
                correction ^= pivots[j]
                mask ^= (pivots[j] >> shift) & BLOCK
        return mask, correction

    targets = {}
    for mask in allowed:
        residue, adjustment = reduce(mask)
        targets.setdefault(residue, []).append(adjustment)
    new_offsets = []
    for v in offsets:
        residue, adjustment = reduce((v >> shift) & BLOCK)
        for target in targets.get(residue, ()):
            new_offsets.append(v ^ adjustment ^ target)
    return new_offsets, kernel


# These two solutions save a player at a cost of two larger local systems.
# Each hexadecimal entry is one upper triangular form in PAIRS order,
# with the first pair (1, 2) at the least significant bit.
LARGER = {
    "C4 x C2": (
        (0, 2, 4, 5, 6, 7),
        (0x80000, 0x1C3600, 0x5000, 0x40300, 0x104740, 0x2240),
        (1, 2, 1, 1, 2, 1),
    ),
    "Q8": (
        (0, 1, 2, 3, 4),
        (0x134000, 0x106000, 0x17AA94, 0x1BCCA4, 0xF4630),
        (2, 1, 1, 1, 2),
    ),
}


def qubits(mask):
    assert 0 <= mask <= BLOCK
    rows = [0] * 8
    for i, (s, t) in enumerate(PAIRS):
        if (mask >> i) & 1:
            rows[s] |= 1 << t
            rows[t] |= 1 << s
    pivots = {}
    for v in rows:
        while v:
            i = v.bit_length() - 1
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    assert len(pivots) % 2 == 0
    return len(pivots) // 2


def verify_larger():
    for name, (players, blocks, sizes) in LARGER.items():
        n, mul, _, _ = BINARY[name]
        assert len(players) == len(blocks) and len(set(players)) == len(players)
        assert set(players) <= set(range(n))
        solution = sum(mask << (j * len(PAIRS)) for j, mask in enumerate(blocks))
        assert tuple(map(qubits, blocks)) == sizes
        for row, rhs in equations(n, mul, players):
            assert (row & solution).bit_count() % 2 == rhs
        print(f"{name}: players {players}, qubits {sizes}")


def check_minima(allowed):
    # Translate one of the selected players to the identity.
    # Smaller sets can be padded with zeros to size minimum - 1.
    for name, (n, mul, single, _) in BINARY.items():
        minimum = len(LARGER[name][0]) if name in LARGER else len(single)
        for size in (minimum - 1, minimum):
            total = feasible = 0
            for others in combinations(range(1, n), size - 1):
                players = (0,) + others
                v, basis = affine_space(n, mul, players)
                total += 1
                if v is None:
                    continue
                assert size == minimum
                feasible += 1
                if name == "Q8":
                    counts = [
                        len(intersect_block([v], basis, j, allowed)[0])
                        for j in range(size)
                    ]
                    assert sorted(counts) == [0, 0, 96, 96, 96]
            expected = {"C2^3": 21, "C4 x C2": 21, "D8": 9, "Q8": 20, "A4": 20}
            assert feasible == (0 if size < minimum else expected[name])
            print(f"{name}: {size} players, {feasible}/{total} consistent")


def check_six(allowed):
    """On C4 x C2 even one unrestricted block does not suffice at six."""
    for removed in ((0, 1), (0, 2), (0, 4)):
        players = tuple(i for i in range(8) if i not in removed)
        v, basis = affine_space(8, abelian, players)
        assert v is not None
        peaks = []
        for free in range(6):
            offsets, direction = [v], basis
            pending = set(range(6)) - {free}
            peak = 1
            while offsets and pending:
                # The choice of the next block affects only the run time.
                def score(j):
                    first, _ = intersect_block([offsets[0]], direction, j, allowed)
                    return len(first), j

                j = min(pending, key=score)
                pending.remove(j)
                offsets, direction = intersect_block(offsets, direction, j, allowed)
                peak = max(peak, len(offsets))
            assert not offsets
            peaks.append(peak)
        print(f"omit {removed}: affine dimension {len(basis)}, coset peaks {peaks}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    check_strategies()
    verify_larger()
    allowed_blocks = local_forms()
    check_minima(allowed_blocks)
    check_six(allowed_blocks)
