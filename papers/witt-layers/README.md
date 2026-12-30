<!-- 378 algebra -->
# Witt lengths in the K-theory of truncated polynomial algebras

[PDF, 13 pages](paper.pdf) · [TeX](paper.tex) · [Sections](witt-layers/) · [Lean](../../standalone/block-invariants/formal/CommutingLifts/WittLayersIdentify.lean)

The lengths of the additive Witt groups for a truncated polynomial
algebra are given for arbitrary truncation exponents over a perfect
coefficient algebra of positive characteristic. A finite recovery
procedure works over an unknown finite field.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean treats the triangular changes of coordinates, lifting,
valuation bounds, scalar identities and recovery from the specified
data. The topological input, its spectral calculations, passage to
weight diagrams and the interpretation as K-groups use the paper.

[Build and replay](../../standalone/block-invariants/) · 12 modules in the lists below · 65 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [wt-cells](../../standalone/block-invariants/checks/wt-cells-axioms.lean) | [List](../../standalone/block-invariants/evidence/wt-cells-modules.list) | `CommutingLifts.WittLayers.degree`, `CommutingLifts.WittLayers.Ray.ht_le`, `CommutingLifts.WittLayers.Character.at_identity` |
| [wt-inverse](../../standalone/block-invariants/checks/wt-inverse-axioms.lean) | [List](../../standalone/block-invariants/evidence/wt-inverse-modules.list) | `CommutingLifts.WittLayers.Sample.perm`, `CommutingLifts.WittLayers.Sample.difference`, `CommutingLifts.WittLayers.Sample.identify` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/block-invariants/), run

~~~sh
python3 examples/witt_layers.py
python3 examples/witt_recovery.py
~~~
