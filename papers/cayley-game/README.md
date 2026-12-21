<!-- 321 algebra -->
# Ordered refutations and perfect strategies for Cayley XOR games

AxelHu, with Codex · Preprint 321 · [PDF](paper.pdf) · [TeX](paper.tex)

This paper answers the last question in
[Tang et al., §5](https://arxiv.org/abs/2608.11139v1).
Player a in a finite group H receives g on clause E_g and ga on
clause O_g. The target is negative only on O_e. Clauses may be repeated.
An ordered lift has the prescribed alternating counts and reduces to
the empty list separately at every player by adjacent equal deletions.

| Sylow 2-subgroup P of H | Refutation | Second-order test on odd multiples | Perfect quantum strategy |
| --- | --- | --- | --- |
| Cyclic, including trivial | Yes | Passes over the integers | Impossible |
| Klein four with a normal odd-order complement | No | Passes modulo 2, fails modulo 4 | Local dimension four suffices, Pauli impossible |
| All other noncyclic cases | No | Fails modulo 2 | Pauli possible |

Theorem 3.1 transfers an ordered lift from a quotient by row symmetries
of any finite table. It keeps stabilizer multiplicities. The existence
of a refutation permits a nontrivial index on the alternating counts.
In Section 4 the index is one on S₃ and three on C₃ × C₃. The latter
obstruction first appears in degree three.

Corollary 5.3 gives an exponential estimate in the sum of the lightest
clause probabilities for independent repetitions in the cyclic Sylow
case. In the other cases scalar correlation stays at least 1/2 even
under arbitrary joint laws. This concerns a single product of the signs
over all repetitions.

Propositions 7.1 and 7.2 give an exact rank criterion for Pauli strategies
and sharp bounds on the number of players with nondeterministic observables.
Whenever a perfect Pauli strategy exists, seven players with one qubit
each suffice, or six with two larger registers of two qubits each.
C₄ × C₂ attains both bounds. Corollary 7.3 deduces the general
four-party limitation from
[Diao's stabilizer classification](https://hexagonmath.org/pdf/2612.03826v1).
The group-specific finite checks are independent of that result.

## Verification

Run from the repository root. The [Lean entry point](../../formal/CayleyGame.lean)
imports 43 source modules. The [statements](Statement.lean) and
[axiom audit](Audit.lean) are checked separately.

```sh
lake build CayleyGame
lake env lean -t0 -j1 -DwarningAsError=true papers/cayley-game/Statement.lean
lake env lean -t0 -j1 -DwarningAsError=true papers/cayley-game/Audit.lean
lake env leanchecker -v CayleyGame
```

The formal development includes the following results.

- [Orbit transfer](../../formal/CayleyGame/Quotient.lean) uses the actual row quotient, list cancellations and all integer row counts.
- [Refutation and integer classification](../../formal/CayleyGame/Classification.lean) treats all finite groups and integer multiplicities. The [modular classification](../../formal/CayleyGame/Modulus.lean) includes every integer modulus after taking modulus zero to denote the integral test. The [normalized mixed array](../../formal/CayleyGame/Beta.lean) gives a proof independent of the strategy tables.
- A [bilinear certificate](../../formal/CayleyGame/Certificate.lean) obstructs odd lifts under the stated defect hypothesis. The [Pauli exclusion](../../formal/CayleyGame/Pauli.lean) uses the algebraic commutation and eigenvector laws.

The quantum constructions, scalar estimates, index examples and Pauli
resource calculations are manuscript arguments. The finite calculations
are independent of the Lean build. Use Python 3.10 or later with assertions
enabled. Both programs use only the standard library.

```sh
python3 tools/check_cayley_game.py
python3 tools/check_cayley_three.py
```

[The strategy verifier](../../tools/check_cayley_game.py) checks all six
groups, the proposed states, the binary linear systems and the rank bounds.
For C₄ × C₂ it checks all 18 cases with one unrestricted block on six
players, with at most 32,768 surviving cosets at any stage.
[The cubic verifier](../../tools/check_cayley_three.py) checks 324 pair
and 5,832 cyclic identities, the cubic functional and the 54-clause word
at all nine players.

To rebuild the paper, run twice from this directory.

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex
```
