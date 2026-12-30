<!-- 376 algebra -->
# Chromatic cohomology and current Lie algebras

[PDF, 16 pages](paper.pdf) · [TeX](paper.tex) · [Sections](chromatic-tail/) · [Lean](../../standalone/chromatic-homology/formal/CommutingLifts/ChromaticTailTruncatedForms.lean)

A multilinear Lie complex computes graph cohomology over a
commutative algebra. For truncated polynomials a marked tree
determines the last nonzero group. The uniform extension in
Section 11 uses [the higher-degree formulas](../chromatic-slice/).

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean treats the diagonal and cotangent quotients, the transfer,
the primitive splitting in directed coordinates, Kähler differentials
and the current algebra calculation for test modules. The passage
from Lie relations to these coordinates, the comparison of complexes,
tree assembly and enumerations use the manuscript.

[Build and replay](../../standalone/chromatic-homology/) · 14 modules in the lists below · 46 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [ct-complete](../../standalone/chromatic-homology/checks/ct-complete-axioms.lean) | [List](../../standalone/chromatic-homology/evidence/ct-complete-modules.list) | `CommutingLifts.ChromaticTail.Y_nil`, `CommutingLifts.ChromaticTail.Current.invariant`, `CommutingLifts.ChromaticTail.integralCurrent` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/chromatic-homology/), run

~~~sh
python3 examples/chromatic_tail.py --matrices tree-matrices
python3 examples/chromatic_lie.py
python3 examples/chromatic_tree.py
~~~

The second and third calculations use SymPy 1.14.0.
