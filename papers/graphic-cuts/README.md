<!-- 372 algebra -->
# Powers of differences and Cox rings of intersection points

[PDF, 21 pages](paper.pdf) · [TeX](paper.tex) · [Sections](graphic-cuts/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/GraphicCutsCycles.lean)

Edgewise bounds on directional degrees admit a tree basis. The
result gives a test for lattice points in alcoved polytopes and
a construction for the finite generation problem for Cox rings
of intersection points of a uniform arrangement.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean checks the formal translation basis over a domain,
normal products on trees, the point count, the closed-walk test
for tight integer bounds, dilation and selected computations in the
nine-point argument. The presentations, apolarity, geometry,
finite generation and flatness theorems use the paper. See Section 12.

[Build and replay](../../standalone/llt-graphs/) · 26 modules in the lists below · 69 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [gc-all](../../standalone/llt-graphs/checks/gc-all-axioms.lean) | [List](../../standalone/llt-graphs/evidence/gc-all-modules.list) | `CommutingLifts.GraphicCuts.Top.bound`, `CommutingLifts.GraphicCuts.Shift.deg_add`, `CommutingLifts.GraphicCuts.Shift.strict_rank` |
| [gc-grid](../../standalone/llt-graphs/checks/gc-grid-axioms.lean) | [List](../../standalone/llt-graphs/evidence/gc-grid-modules.list) | `CommutingLifts.GraphicCuts.Grid.bounds`, `CommutingLifts.GraphicCuts.Grid.concurrent_positive`, `CommutingLifts.GraphicCuts.Grid.thresholds` |
| [gc-packs](../../standalone/llt-graphs/checks/gc-packs-axioms.lean) | [List](../../standalone/llt-graphs/evidence/gc-packs-modules.list) | `CommutingLifts.GraphicCuts.Shift.charge_eq`, `CommutingLifts.GraphicCuts.Top.pack_up`, `CommutingLifts.GraphicCuts.Shift.rank_iff_cycles` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/llt-graphs/), run

~~~sh
python3 examples/graphic_cuts.py
~~~
