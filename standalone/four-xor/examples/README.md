# Four-player XOR reference sampler

Requires Python 3.10+ and NumPy. Run from this directory.

```sh
python3 sampler.py --n 1024
python3 sampler.py --n 4 --save game.npy --rounds 2 --show
python3 sampler.py --matrices game.npy --show
python3 check_sampler.py
```

The first command samples a game and a round. The second saves a new
matrix triple, failing if the file already exists. The third reuses
that game with fresh right questions. Only the deterministic checks use
a seeded test generator, with optional `--seed 123`. The sampler uses
the operating system's random source.

The `.npy` array has shape `(3,n,n)` and binary integer entries in order
`U23, U24, U34`. A game uses the first `3*n*n` random bits, read from
the low end of each byte in row-major order. Each round uses another
`112*n` random bits for `u,v`. Each question contains `7*n` bytes.
Within a question, concatenate the four blocks in increasing order,
the two copies in each block, then the coordinates in increasing order.
Use 4, 6, 8 and 10 bits per coordinate respectively, low bit first in
each coordinate and byte. Hex displays bytes in their stored order.

## Reproducible example

```python
from sampler import Game

game = Game([[[0, 1], [1, 0]], [[1, 1], [0, 1]], [[1, 0], [1, 0]]])
u = bytes.fromhex("000102030405060708090a0b0c0d")
v = bytes.fromhex("02274c7196bbe0052a4f7499bee3")
r = game.evaluate(u, v)
print(r.a.hex(), r.b.hex(), r.sign)
# 0d6879f904b238e96a32c3a145a1 02284e749ac0e60c32587e948af0 -1
```

The ordered questions are `(r.a, r.b, r.u, r.v)`. The target is the
product of four output signs. Call `game.sample()` to draw a fresh round.

## Scope and verification

`sampler.py` implements the integer lift of M and the two signed carries
in Section 4. The lower off-diagonal blocks act as `-H U.T H`.
Floor division keeps residues canonical even for negative entries.
Time is quadratic in n. Only the three input matrices require quadratic
storage. The sampler never assembles M, J or K.

`check_sampler.py` independently constructs the four rational alternating
forms, including the full off-diagonal part of K. It uses Python integer
matrices scaled by 1024. After triangular polarization it evaluates
the combined phase numerator modulo 2048 and compares with the carry
sign. It also checks exact residues, signed carries and all columns of
the integer lift. The dense reference accepts only n = 2, 4 or 6.

The default check reports the example and 2,040 further checks on 24 triples.
`truncation_flip` counts signs that would change if negative quotients
were truncated toward zero. `fractional_cross` counts fractional
off-diagonal contributions to the local second quadratic form before
halving. `cross_change` counts nonzero changes in that contribution
upon reduction, all verified to be even integers. The first command above draws
one n = 1024 draw with 57,344 bits per question.

These checks verify evaluation and encoding only. They do not certify
the commutator-rank condition, the hardness of any individual triple or
the asymptotic claims at a particular n.
