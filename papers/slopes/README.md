<!-- 395 algebra -->
# The Hilb-vs-Quot comparison and the ordered product of Newton slopes

[PDF, 21 pages](paper.pdf) · [TeX](paper.tex) · [Sections](slopes/) · [Lean](../../standalone/curve-flags/formal/CommutingLifts/SlopesCut.lean)

For a finite projection of a reduced plane curve germ the two
parabolic series are expressed by the same ordered product after
changing the parameter. The order records different Newton slopes.
The proof uses [cyclic vectors](../cyclic/) for two finite flag
arguments and at slope one, and thus depends on the [torus
comparison](../torus/).

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean solves the cut equation on a subspace with no nonzero
invariant part, checks both rotation estimates, treats the unit
factor in the finite-jet cokernel and proves a uniqueness argument
with separation by a pairing as a hypothesis. The geometric
identifications, monodromy, Hall action formulas and comparison of
weight polynomials are proved in the paper.

[Build and replay](../../standalone/curve-flags/) · 4 modules in the lists below · 22 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [slopes](../../standalone/curve-flags/checks/slopes-axioms.lean) | [List](../../standalone/curve-flags/evidence/slopes-modules.list) | `Slopes.cut_solve`, `Slopes.graded_solution`, `Slopes.ReverseRotation.wellFounded`, `Slopes.probe_cokernel`, `Slopes.determined` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/curve-flags/), run

~~~sh
python3 examples/slope_pairing.py
python3 examples/slope_checks.py
~~~

The pairing tests include an example sensitive to order. Direct
counts use examples over fields of size three or five. The numerical
comparisons of series use two auxiliary primes.
