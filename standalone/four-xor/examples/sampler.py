#!/usr/bin/env python3
"""Reference sampler for the four-player XOR game in Section 4.

A game fixes U23, U24, U34 in this order. Each round samples fresh u and v.
The sampler evaluates the predicate. It does not test the hardness condition.
"""

from __future__ import annotations

import argparse
import os
from dataclasses import dataclass
from pathlib import Path

import numpy as np


WIDTHS = (4, 6, 8, 10)
ORDERS = np.array([1 << width for width in WIDTHS], dtype=np.int64)[:, None, None]
# Python indices are zero based. Differences of indices in e_ij are unchanged.
BLOCKS = ((1, 2), (1, 3), (2, 3))


def validate_size(n: int) -> None:
    if n <= 0 or n % 2:
        raise ValueError("n must be positive and even")
    # Each output is bounded by 1023 * (2 + 3 * 128 * n), including u.
    if 1023 * (2 + 384 * n) > np.iinfo(np.int64).max:
        raise ValueError("n exceeds the safe signed integer range")


def matrices_from_bytes(n: int, data: bytes) -> np.ndarray:
    """Use the first 3*n*n bits, low bit first, then row-major order."""
    validate_size(n)
    count = 3 * n * n
    if len(data) != (count + 7) // 8:
        raise ValueError("incorrect number of bytes for the matrix triple")
    bits = np.unpackbits(np.frombuffer(data, dtype=np.uint8), bitorder="little")
    return bits[:count].reshape(3, n, n)


def random_matrices(n: int) -> np.ndarray:
    """Draw a fresh game from the operating system's random source."""
    validate_size(n)
    return matrices_from_bytes(n, os.urandom((3 * n * n + 7) // 8))


def unpack_question(data: bytes, n: int) -> np.ndarray:
    """Decode a 56*n-bit question as four ordered pairs of n-vectors."""
    validate_size(n)
    if len(data) != 7 * n:
        raise ValueError("a question must have exactly 7*n bytes")
    bits = np.unpackbits(np.frombuffer(data, dtype=np.uint8), bitorder="little")
    result = np.empty((4, 2, n), dtype=np.int64)
    offset = 0
    for i, width in enumerate(WIDTHS):
        end = offset + 2 * n * width
        rows = bits[offset:end].reshape(2, n, width)
        result[i] = rows @ (1 << np.arange(width, dtype=np.int64))
        offset = end
    return result


def pack_question(w: np.ndarray) -> bytes:
    """Serialize a canonical question, low bits first within each coordinate."""
    chunks = []
    for i, width in enumerate(WIDTHS):
        bits = (w[i, :, :, None] >> np.arange(width)) & 1
        chunks.append(np.packbits(bits, bitorder="little").tobytes())
    return b"".join(chunks)


def apply_h(x: np.ndarray) -> np.ndarray:
    """Apply H to each vector stored along the final axis."""
    left, right = np.split(x, 2, axis=-1)
    return np.concatenate((right, -left), axis=-1)


def apply_g(x: np.ndarray) -> np.ndarray:
    y = apply_h(x)
    y[:, 1] *= -1
    return y


def apply_lambda(x: np.ndarray) -> np.ndarray:
    return np.stack((-x[:, 1], x[:, 0] - x[:, 1]), axis=1)


@dataclass(frozen=True)
class Round:
    a: bytes
    b: bytes
    u: bytes
    v: bytes
    sign: int


class Game:
    """A fixed game, with no dense 8*n by 8*n endomorphism."""

    def __init__(self, matrices: np.ndarray):
        raw = np.asarray(matrices)
        if raw.ndim != 3 or raw.shape[0] != 3 or raw.shape[1] != raw.shape[2]:
            raise ValueError("expected a triple of square matrices of shape (3,n,n)")
        self.n = raw.shape[-1]
        validate_size(self.n)
        if raw.dtype.kind not in "biu" or not np.all((raw == 0) | (raw == 1)):
            raise ValueError("matrix entries must be binary integers")
        self.blocks = raw.astype(np.int64, copy=True)
        self.blocks.flags.writeable = False

    def apply_m(self, v: np.ndarray) -> np.ndarray:
        """Apply the integer lift of M, without reducing intermediate entries."""
        result = apply_lambda(v)
        for j in (1, 2, 3):
            result[0] += (1 << (4 - j)) * v[j]
            result[j] += (1 << (4 + j)) * v[0]
        for (i, j), upper in zip(BLOCKS, self.blocks):
            # Each of the two input vectors is stored as a row.
            result[i] += (1 << (4 + i - j)) * (v[j] @ upper.T)
            # U_ji = -H U_ij^T H over the integers.
            lower_action = -apply_h(apply_h(v[i]) @ upper)
            result[j] += (1 << (4 + j - i)) * lower_action
        return result

    def left(self, u: np.ndarray, v: np.ndarray) -> tuple[np.ndarray, ...]:
        """Return canonical a,b and signed carries c_a,c_b from (carry)."""
        # divmod uses floor division even for negative raw coordinates.
        ca, a = np.divmod(u - self.apply_m(v), ORDERS)
        cb, b = np.divmod(u + v, ORDERS)
        return a, b, ca, cb

    def evaluate(self, u: bytes, v: bytes) -> Round:
        """Compute all four questions and the sign for given right questions."""
        a, b, ca, cb = self.left(unpack_question(u, self.n), unpack_question(v, self.n))
        # Only parities enter (payoff). This also keeps the sums small.
        first = np.sum((ca & 1) * (apply_g(a) & 1))
        second = np.sum((cb & 1) * (apply_g(apply_lambda(b)) & 1))
        sign = 1 - 2 * (int(first + second) & 1)
        return Round(pack_question(a), pack_question(b), u, v, sign)

    def sample(self) -> Round:
        """Use 112*n fresh random bits in this fixed game."""
        return self.evaluate(os.urandom(7 * self.n), os.urandom(7 * self.n))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--n", type=int, help="sample three new binary n-by-n matrices")
    source.add_argument("--matrices", type=Path, help="load U23,U24,U34 from one .npy array")
    parser.add_argument("--save", type=Path, help="save this triple as a new .npy file")
    parser.add_argument("--rounds", type=int, default=1)
    parser.add_argument("--show", action="store_true", help="include the four questions in hex")
    args = parser.parse_args()
    if args.rounds <= 0:
        parser.error("--rounds must be positive")
    if args.matrices is None:
        matrices = random_matrices(args.n)
    else:
        matrices = np.load(args.matrices, allow_pickle=False)
    game = Game(matrices)
    if args.save is not None:
        with args.save.open("xb") as target:
            np.save(target, matrices.astype(np.uint8), allow_pickle=False)

    print(f"n={game.n}  matrix bits={3 * game.n**2}  bits per round={112 * game.n}")
    for k in range(1, args.rounds + 1):
        result = game.sample()
        questions = (result.a, result.b, result.u, result.v)
        sizes = tuple(8 * len(w) for w in questions)
        if sizes != (56 * game.n,) * 4 or result.sign not in (-1, 1):
            raise ArithmeticError("invalid question length or sign")
        print(f"round {k}  question bits={sizes}  sign={result.sign:+d}")
        if args.show:
            for label, w in zip("abuv", questions):
                print(f"{label}={w.hex()}")


if __name__ == "__main__":
    main()
