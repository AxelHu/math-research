<!-- 374 algebra -->
# Three-colourings of prisms and nonfree modules on reduced arc spaces

[PDF, 14 pages](paper.pdf) · [TeX](paper.tex) · [Sections](prism-arcs/) · [Lean](../../standalone/chromatic-homology/formal/CommutingLifts/PrismArcsTorsion.lean)

Three parameters suffice for nonfree modules over symmetric polynomials
on the reduced arc space of an order polytope. A four-step recurrence
computes the defect for a family of prisms.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean computes the ungraded torsion of the returned path algebra over
the ground ring, including the recurrence, the two-periodic homology
and the terminal quotient. See `integralLadder` with one fewer open step
than the number of rungs. The grading, free shifts, evaluation images,
specialization and applications to arcs and chromatic cohomology use
the paper.

[Build and replay](../../standalone/chromatic-homology/) · 22 modules in the lists below · 39 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [pa-four](../../standalone/chromatic-homology/checks/pa-four-axioms.lean) | [List](../../standalone/chromatic-homology/evidence/pa-four-modules.list) | `CommutingLifts.PrismArcs.Board.up`, `CommutingLifts.PrismArcs.Board.cross`, `CommutingLifts.PrismArcs.Board.four` |
| [pa-model](../../standalone/chromatic-homology/checks/pa-model-axioms.lean) | [List](../../standalone/chromatic-homology/evidence/pa-model-modules.list) | `CommutingLifts.PrismArcs.Board.adjoint`, `CommutingLifts.PrismArcs.Board.even_step`, `CommutingLifts.PrismArcs.polynomialModel` |
| [pa-torsion](../../standalone/chromatic-homology/checks/pa-torsion-axioms.lean) | [List](../../standalone/chromatic-homology/evidence/pa-torsion-modules.list) | `CommutingLifts.PrismArcs.Board.dvd_X`, `CommutingLifts.PrismArcs.Board.sat_path`, `CommutingLifts.PrismArcs.integralLadder` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/chromatic-homology/), run

~~~sh
python3 examples/prism_arcs.py
~~~
