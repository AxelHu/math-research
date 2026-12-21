<!-- 313 algebra -->
# Perfect strategies for the Klein XOR game and the smallest failures of ordered cancellation

AxelHu, with Codex · Preprint 313 · [PDF](paper.pdf) · [TeX](paper.tex)

The [Klein four-group game of Tang, Zhu, Bai, Wang and Chen](https://arxiv.org/abs/2608.11139v1)
has a perfect strategy with **local dimension four**, and every player
needs at least four dimensions. The state has 32 nonzero amplitudes.
If all four local ranks are four, it is unique up to local unitaries
with the parties fixed. In general every positive eigenvalue of each
local density matrix has multiplicity divisible by four.

Among four-player supports of at most eight distinct clauses, the
Klein table is the unique exception to ordered lifting, up to relabelling.
Its liftable relations are exactly the even multiples of one generator.
This classifies the smallest examples by cardinality. It leaves open
the general classification of larger inclusion-minimal supports.

For at most three active questions apiece, Theorem 5.1 compares the
GHZ-equatorial and commuting-operator losses uniformly over clause
weights. A direct determinant bound gives the comparison without
enumeration. The sharp maximum primitive circuit length is 74, by an
additional finite computation. The two game values agree at every
choice of weights when the relation lattice has rank at most one.

## Verification

The [Lean library](../../formal/KleinGame.lean) proves both the construction and the
dimension lower bound. [Statement.lean](Statement.lean) collects the results.
The construction checks Hermitian involutions, normalization, all eight
tensor eigenvector equations and the obstruction to equatorial phases.
The lower bound starts from the signed tensor equations for involutions
of arbitrary finite sizes. It permits a family of vectors indexed by an
unobserved reference. Every invariant subspace of the local slice span
has dimension divisible by four. Any nonzero winning vector forces all
four ambient dimensions to be at least four.

The reduction from general measurements, the identification of the
state at equality, the classification of supports, and the quantitative
comparison are proved in the paper. They are outside the Lean proof.

Run from the repository root with Lean and Mathlib 4.29.0.

```sh
lake build KleinGame
lake env lean -DwarningAsError=true papers/klein-game/Statement.lean
lake env lean -DwarningAsError=true papers/klein-game/Audit.lean
lake env leanchecker -v KleinGame
python3 tools/check_klein_game.py
g++ -std=c++17 -O3 tools/check_klein_ternary.cpp -o /tmp/check_klein_ternary
/tmp/check_klein_ternary
```

The [Python check](../../tools/check_klein_game.py) applies all local
matrices with arithmetic modulo eight, verifies the isolation words
and the finite Weyl label calculations, and reconstructs the 2,232
triples of refined pages. It verifies the 2,231 positive witnesses by
deleting adjacent equal letters. It also checks a 16-letter word for
twice the Klein relation. Exclusion of odd multiples follows from the
perfect strategy.

The optional [ternary enumeration](../../tools/check_klein_ternary.cpp)
checks the maximum in Lemma 5.3 with integer arithmetic. The program
also checks the counts in the paper and returns an extremal table for
each number of distinct projected points.

To rebuild the PDF, run the following twice from this directory.

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex
```
