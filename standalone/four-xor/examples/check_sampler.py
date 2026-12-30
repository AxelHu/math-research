#!/usr/bin/env python3
"""Deterministic small-instance checks against exact rational polarizations."""

from __future__ import annotations

import argparse
from collections import Counter
import random

import numpy as np

from sampler import Game, Round, matrices_from_bytes


# All rational matrices in this file have the common denominator DEN.
DEN = 1024


def decode(data: bytes, orders: np.ndarray) -> np.ndarray:
    """Independent mixed-radix decoder using a single Python integer."""
    value = int.from_bytes(data, "little")
    result = []
    for d in orders:
        value, coordinate = divmod(value, d)
        result.append(coordinate)
    assert value == 0
    return np.array(result, dtype=object)


def encode(w: np.ndarray, orders: np.ndarray) -> bytes:
    value = 0
    for x, d in reversed(list(zip(w, orders))):
        assert 0 <= x < d
        value = value * d + x
    return value.to_bytes(7 * (len(orders) // 8), "little")


class ExactModel:
    """Dense rational reference for small n only. No carry formula for the sign."""

    def __init__(self, blocks: np.ndarray):
        n = blocks.shape[1]
        if n not in (2, 4, 6):
            raise ValueError("the dense reference is restricted to n = 2, 4, 6")
        self.n = n
        self.orders = np.repeat([16, 64, 256, 1024], 2 * n).astype(object)
        half = np.eye(n // 2, dtype=object)
        zero = np.zeros_like(half)
        h = np.block([[zero, half], [-half, zero]])
        g = np.kron(np.diag([1, -1]).astype(object), h)
        diag = np.kron(np.array([[0, -1], [1, -1]], dtype=object), np.eye(n, dtype=object))

        # The reference uses one-based block indices as in the paper.
        u23, u24, u34 = blocks.astype(object)
        upper = {(2, 3): u23, (2, 4): u24, (3, 4): u34}
        for j in range(2, 5):
            upper[1, j] = np.eye(n, dtype=object)

        def m_block(i: int, j: int) -> np.ndarray:
            if i == j:
                return diag
            u = upper[i, j] if i < j else (-h) @ upper[j, i].T @ h
            return 2 ** (4 + i - j) * np.kron(np.eye(2, dtype=object), u)

        m = np.block([[m_block(i, j) for j in range(1, 5)] for i in range(1, 5)])
        j_form = np.kron(np.diag([64, 16, 4, 1]).astype(object), g)
        k_form = j_form @ m
        # The right forms are the negative rational restrictions to (u,u)
        # and (-Mv,v). This includes all off-diagonal contributions of K.
        skews = (j_form, k_form, -j_form - k_form, -m.T @ j_form @ m - k_form)
        identity = np.eye(8 * n, dtype=object)
        blank = np.zeros_like(identity)
        self.projections = (
            np.hstack((identity, -m)),
            np.hstack((identity, identity)),
            np.hstack((identity, blank)),
            np.hstack((blank, identity)),
        )
        self.local = tuple(np.triu(a, 1) for a in skews)
        for skew, part in zip(skews, self.local):
            assert np.array_equal(part - part.T, skew)
            assert not np.any((skew * self.orders) % DEN)
        assert not np.any((m * self.orders) % self.orders[:, None])
        self.total = sum(p.T @ l_form @ p for p, l_form in zip(self.projections, self.local))
        assert np.array_equal(self.total, self.total.T)
        assert not np.any((self.total * np.tile(self.orders, 2)) % DEN)

        # Isolate the cross-block part of K only for a diagnostic.
        self.cross = self.local[1].copy()
        for i in range(4):
            block = slice(2 * n * i, 2 * n * (i + 1))
            self.cross[block, block] = 0
        assert np.any(self.cross)
        self.g = np.kron(np.eye(4, dtype=object), g)

    def check(self, game: Game, u: bytes, v: bytes, stats: Counter) -> Round:
        right = (decode(u, self.orders), decode(v, self.orders))
        z = np.concatenate(right)
        raw = tuple(p @ z for p in self.projections)
        canonical = tuple(w % self.orders for w in raw)

        # The complete phase is exp(2*pi*i*numerator/(2*DEN)).
        numerator = -(z @ self.total @ z)
        numerator += sum(w @ part @ w for w, part in zip(canonical, self.local))
        assert isinstance(numerator, int)
        assert numerator % DEN == 0
        expected = 1 if numerator % (2 * DEN) == 0 else -1
        questions = tuple(encode(w, self.orders) for w in canonical)
        result = game.evaluate(u, v)
        assert result == Round(*questions, expected), (self.n, u.hex(), v.hex())

        # Independently check exact signed carries, not only their parities.
        u_vec, v_vec = [w.astype(np.int64).reshape(4, 2, self.n) for w in right]
        a, b, ca, cb = game.left(u_vec, v_vec)
        for w, r, question, carry in zip(canonical, raw, (a, b), (ca, cb)):
            assert np.array_equal(question.ravel(), w)
            assert np.array_equal(w + self.orders * carry.ravel(), r)

        # Exercise cases in which truncation toward zero would flip the sign.
        bad = (raw[0] < 0) & (canonical[0] != 0)
        truncation_flip = (bad @ self.g @ canonical[0]) % 2
        cross_term = canonical[1] @ self.cross @ canonical[1]
        cross_change = raw[1] @ self.cross @ raw[1] - cross_term
        assert cross_change % (2 * DEN) == 0
        stats["rounds"] += 1
        stats["negative_a"] += int(np.any(ca < 0))
        stats["truncation_flip"] += int(truncation_flip)
        stats["nonzero_b"] += int(np.any(cb))
        stats["fractional_cross"] += int(cross_term % DEN != 0)
        stats["cross_change"] += int(cross_change != 0)
        stats["minus"] += int(expected == -1)
        return result


def triples(n: int, rng: random.Random):
    yield np.zeros((3, n, n), dtype=np.uint8)
    yield np.ones((3, n, n), dtype=np.uint8)
    yield np.stack([np.eye(n, dtype=np.uint8)] * 3)
    for _ in range(5):
        data = rng.randbytes((3 * n * n + 7) // 8)
        raw = int.from_bytes(data, "little")
        expected = [(raw >> i) & 1 for i in range(3 * n * n)]
        blocks = matrices_from_bytes(n, data)
        assert blocks.ravel().tolist() == expected
        yield blocks


def inputs(model: ExactModel, rng: random.Random):
    orders = model.orders
    zero = np.zeros_like(orders)
    one = np.ones_like(orders)
    top = orders - 1
    for u, v in ((zero, zero), (top, top), (top, one), (one, top), (zero, top)):
        yield encode(u, orders), encode(v, orders)
    # Probe every column of the signed lift M, even if the residue vanishes.
    for j in range(len(orders)):
        basis = zero.copy()
        basis[j] = 1
        yield encode(zero, orders), encode(basis, orders)
    for _ in range(48):
        yield rng.randbytes(7 * model.n), rng.randbytes(7 * model.n)


def example() -> None:
    blocks = np.array([[[0, 1], [1, 0]], [[1, 1], [0, 1]], [[1, 0], [1, 0]]])
    u = bytes.fromhex("000102030405060708090a0b0c0d")
    v = bytes.fromhex("02274c7196bbe0052a4f7499bee3")
    result = ExactModel(blocks).check(Game(blocks), u, v, Counter())
    assert result.a.hex() == "0d6879f904b238e96a32c3a145a1"
    assert result.b.hex() == "02284e749ac0e60c32587e948af0"
    assert result.sign == -1
    print(f"example  a={result.a.hex()}  b={result.b.hex()}  sign={result.sign:+d}")


def main() -> None:
    if not __debug__:
        raise RuntimeError("run these exact checks with Python assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=20261221)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    print(f"deterministic test seed={args.seed}")
    example()
    for n in (2, 4, 6):
        stats = Counter()
        for blocks in triples(n, rng):
            model = ExactModel(blocks)
            game = Game(blocks)
            for u, v in inputs(model, rng):
                model.check(game, u, v, stats)
        assert 0 < stats["minus"] < stats["rounds"]
        assert all(count > 0 for count in stats.values())
        print(f"n={n}  triples=8  " + "  ".join(f"{k}={v}" for k, v in stats.items()))
    print("Exact question, carry and rational-phase checks passed.")


if __name__ == "__main__":
    main()
