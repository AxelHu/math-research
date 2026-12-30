<!-- 361 algebra -->
# One degree below the fusion bound

[PDF, 13 pages](paper.pdf) · [TeX](paper.tex) · [Sections](jet-next/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/JetNextAssembly.lean)

For an arbitrary list the image in the dual truncated Weyl module
one degree below the interpolation bound is independent of the
distinct evaluation points. For the balanced list the whole degree
occurs, even on finite alphabets. The paper also gives a Pieri rule.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean proves the isolated transfer identities, repeated-block
cancellation, mixed derivative and orbit calculations, the assembly
from a common basis and local decompositions, and Pieri path bounds.
The common basis, local decompositions, geometric continuation and
the applications to actual representations are paper arguments.

[Build and replay](../../standalone/llt-graphs/) · 13 modules in the lists below · 30 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [nt-lift](../../standalone/llt-graphs/checks/nt-lift-axioms.lean) | [List](../../standalone/llt-graphs/evidence/nt-lift-modules.list) | `Adapted.inside`, `Lift.diagonal_one`, `Lift.assemble` |
| [nt-pieri](../../standalone/llt-graphs/checks/nt-pieri-axioms.lean) | [List](../../standalone/llt-graphs/evidence/nt-pieri-modules.list) | `Pieri.Step.preserves`, `Pieri.shortest`, `Pieri.Gap.socle` |
| [nt-triple](../../standalone/llt-graphs/checks/nt-triple-axioms.lean) | [List](../../standalone/llt-graphs/evidence/nt-triple-modules.list) | `Tags.long_unique`, `Tags.sep_second`, `Blocks.Action.Orbit.right_fixed` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/llt-graphs/), run

~~~sh
python3 examples/jet_next_check.py 6 14
~~~
