<!-- 396 algebra -->
# Top components of generating lattices and rectangular Kostka polynomials

[PDF, 23 pages](paper.pdf) · [TeX](paper.tex) · [Sections](rectangles/) · [Lean](../../standalone/curve-flags/formal/CommutingLifts/RectanglesOptimizer.lean)

The largest colength and the maximum dimension are considered
separately for generating lattices with variable branch ranks and
partial flags. Later sections use the normalization side of the
[ordered formula](../slopes/) and rectangular Kostka polynomials.
Intervals of maximal dimension concern attainment. They give no claim
about closure relations between different colengths.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean checks the linear gluing equation with a specified section,
the optimization of twice the integer table cost, monotonicity and
strict inequalities, and sorting under the stated exchange law.
The geometric interpretation, Hall and fusion inputs, and identification
of top components use the paper.

[Build and replay](../../standalone/curve-flags/) · 8 modules in the lists below · 37 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [rectangles](../../standalone/curve-flags/checks/rectangles-axioms.lean) | [List](../../standalone/curve-flags/evidence/rectangles-modules.list) | `Rectangles.flagEquation_dimension`, `Rectangles.optimal_table`, `Rectangles.monotone_cost`, `Rectangles.strict_diagonal`, `Rectangles.order_tiles` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/curve-flags/), run

~~~sh
python3 examples/rectangle_checks.py
python3 examples/rectangle_determinant.py
~~~

Tests include finite type and flag pairs, fermionic and Kostka
computations, lattice counts and rational path specializations.
