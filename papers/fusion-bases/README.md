<!-- 357 algebra -->
# Simultaneous bases for two-point fusion and powers of differences on an annulus

[PDF, 20 pages](paper.pdf) · [TeX](paper.tex) · [Sections](fusion-bases/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/FusionBasesLifting.lean)

The annular interpolation test controls common leading lines for dual
fusion products. It gives simultaneous bases through rank three or
width five, an intersection test with unbounded parameters and an
obstruction to a direct generalization of the test. The final sections
give a second approach through convolution and pairings.

For the simultaneous-basis theorem without the rank and width
restrictions, see the [Cartier argument](../fusion-cartier/).

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean covers the path and fiber estimates, two-power and parity tests,
evaluation and annihilation on the square-zero box, lifting by a
dimension argument, the matching scan and the string bijection.
The topology of the annulus, the identifications of modules,
convolution and the final basis results use the paper proofs.

[Build and replay](../../standalone/llt-graphs/) · 12 modules in the lists below · 49 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [sb-evaluation](../../standalone/llt-graphs/checks/sb-evaluation-axioms.lean) | [List](../../standalone/llt-graphs/evidence/sb-evaluation-modules.list) | `TestBox.kills`, `TestBox.Intertwines.pows`, `lift_value` |
| [sb-fibers](../../standalone/llt-graphs/checks/sb-fibers-axioms.lean) | [List](../../standalone/llt-graphs/evidence/sb-fibers-modules.list) | `Fiber.Paths.graft`, `Fiber.fresh_cut`, `Fiber.point_pinned` |
| [sb-strings](../../standalone/llt-graphs/checks/sb-strings-axioms.lean) | [List](../../standalone/llt-graphs/evidence/sb-strings-modules.list) | `Matching.lipschitz`, `Matching.connect_bounds`, `Matching.reaches` |
| [sb-winding](../../standalone/llt-graphs/checks/sb-winding-axioms.lean) | [List](../../standalone/llt-graphs/evidence/sb-winding-modules.list) | `Annular.longer`, `Annular.Paths.le_left`, `Annular.Paths.ranks` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/llt-graphs/), run

~~~sh
python3 examples/fusion_bases.py
python3 examples/fusion_gluing_check.py
python3 examples/fusion_basis_check.py 12 1400
~~~

The last command includes the larger sample. Omit `1400` to keep the deterministic small shapes only.
