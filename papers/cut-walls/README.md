<!-- 364 algebra -->
# A wall exact sequence for truncated Weyl modules

[PDF, 10 pages](paper.pdf) · [TeX](paper.tex) · [Sections](cut-walls/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/CutWallsWeyl.lean)

At a positive weak local minimum of the cut profile, moving the
corresponding gap across the wall gives a short exact sequence.
Its quotient is determined by the two shorter sides. A dimension
recursion also yields a basis adapted to several walls.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean checks the triangular descent, the induced cokernel maps,
syzygy lifting under the stated expansions, divided differences,
the basis argument and the excess formula. The incidence geometry,
realization of the expansions and representation-theoretic
identifications are paper proofs.

[Build and replay](../../standalone/llt-graphs/) · 8 modules in the lists below · 28 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [wl-basis](../../standalone/llt-graphs/checks/wl-basis-axioms.lean) | [List](../../standalone/llt-graphs/evidence/wl-basis-modules.list) | `Adapted.independence`, `Differences.common`, `Weyl.excess` |
| [wl-shear](../../standalone/llt-graphs/checks/wl-shear-axioms.lean) | [List](../../standalone/llt-graphs/evidence/wl-shear-modules.list) | `Split.retraction`, `Diagram.exact`, `Cross.off_diagonal` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/llt-graphs/), run

~~~sh
python3 examples/cut_walls.py
~~~
