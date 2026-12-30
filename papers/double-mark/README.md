<!-- 370 algebra -->
# Two marked eigenlines and balanced fusion through width 2r+2

[PDF, 26 pages](paper.pdf) · [TeX](paper.tex) · [Sections](double-mark/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/DoubleMarkMixedBox.lean)

Two marked eigenlines control the divisor defined by the two-rowed
minors of the (r−1)st matrix power. The resulting correction at the
last corner extends the scheme and balanced fusion results to width
2r+2. The construction includes the case of coincident marks.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean covers the corner inclusion and conditional equality, polarized
incidence relations, two chart tests, the marked homotopy, weight
factorization and the mixed overlap criterion with its faithfulness
hypothesis. The paper supplies the geometric inputs, exactness,
vanishing and the fusion argument. Section 16 describes the boundary.

[Build and replay](../../standalone/llt-graphs/) · 10 modules in the lists below · 27 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [dm-core](../../standalone/llt-graphs/checks/dm-core-axioms.lean) | [List](../../standalone/llt-graphs/evidence/dm-core-modules.list) | `ColumnDegrees.product`, `Complement.coefficient`, `Annihilator.equality` |
| [dm-rel](../../standalone/llt-graphs/checks/dm-rel-axioms.lean) | [List](../../standalone/llt-graphs/evidence/dm-rel-modules.list) | `Polar.sum_first`, `Weighted.complex`, `MixedBox.Block.equality` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/llt-graphs/), run

~~~sh
python3 examples/double_mark.py
# Optional larger comparison with 24,180 monomials
python3 examples/double_mark.py --large
~~~
