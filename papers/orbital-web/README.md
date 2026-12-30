<!-- 366 algebra -->
# Multiplicities of matrix-power schemes from planar matchings

[PDF, 13 pages](paper.pdf) · [TeX](paper.tex) · [Sections](orbital-web/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/OrbitalWebRank.lean)

Planar matchings determine the generic lengths on the components
of the scheme defined by the entries of the r-th matrix power for
sizes from r to 2r. The paper gives a graded formula and a separate
description by matrix factorizations.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean covers reconnection and grading identities, the companion
calculation, packing and threshold estimates and the determinant rank
test with nilpotents. The geometric multiplicity, Kazhdan–Lusztig
identification and global length statements use the paper.

[Build and replay](../../standalone/llt-graphs/) · 8 modules in the lists below · 43 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [nw-moves](../../standalone/llt-graphs/checks/nw-moves-axioms.lean) | [List](../../standalone/llt-graphs/evidence/nw-moves-modules.list) | `Local.factor`, `Weights.starts`, `Factor.criterion` |
| [nw-rank](../../standalone/llt-graphs/checks/nw-rank-axioms.lean) | [List](../../standalone/llt-graphs/evidence/nw-rank-modules.list) | `Board.bound`, `Threshold.corner`, `Resolvent.rank_bound` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/llt-graphs/), run

~~~sh
python3 examples/orbital_web.py
~~~
