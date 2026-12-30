<!-- 377 algebra -->
# Integral adjoint homology of partially commutative Lie algebras

[PDF, 22 pages](paper.pdf) · [TeX](paper.tex) · [Sections](graph-adjoint/) · [Lean](../../standalone/chromatic-homology/formal/CommutingLifts/CommutingLeavesOnset.lean)

In each multidegree a single independent set can contribute
torsion for a given prime. When torsion occurs, the ranks in
degrees one and three at one prime distinguish the connected
noncommutation graphs.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean handles the tensor presentations, the row and lattice
calculations, the current algebra presentation, reconstruction
from trace counts and the support calculation from independent marks.
The graph resolutions, cohomological identifications, passage from
torsion ranks to counts and the analytic results use the paper.

[Build and replay](../../standalone/chromatic-homology/) · 39 modules in the lists below · 123 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [cl-complete](../../standalone/chromatic-homology/checks/cl-complete-axioms.lean) | [List](../../standalone/chromatic-homology/evidence/cl-complete-modules.list) | `CommutingLifts.CommutingLeaves.diagonal_step`, `CommutingLifts.CommutingLeaves.splitStream`, `CommutingLifts.CommutingLeaves.Lattice.graph_vanish` |
| [cl-currents](../../standalone/chromatic-homology/checks/cl-currents-axioms.lean) | [List](../../standalone/chromatic-homology/evidence/cl-currents-modules.list) | `CommutingLifts.CommutingLeaves.Current.jac`, `CommutingLifts.CommutingLeaves.Current.P_induction`, `CommutingLifts.CommutingLeaves.Current.current_presentation` |
| [cl-recovery](../../standalone/chromatic-homology/checks/cl-recovery-axioms.lean) | [List](../../standalone/chromatic-homology/evidence/cl-recovery-modules.list) | `CommutingLifts.CommutingLeaves.Reconstruction.first_step`, `CommutingLifts.CommutingLeaves.Reconstruction.finite_coefficients`, `CommutingLifts.CommutingLeaves.Lengths.two_scales` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/chromatic-homology/), run

~~~sh
python3 examples/graph_adjoint.py
python3 examples/graph_current.py
python3 examples/graph_reconstruction.py
~~~
