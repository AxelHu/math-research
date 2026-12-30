<!-- 380 algebra -->
# Abelian defect groups from odd algebraic K-groups

[PDF, 17 pages](paper.pdf) · [TeX](paper.tex) · [Sections](pointed-blocks/) · [Lean](../../standalone/block-invariants/formal/CommutingLifts/PointedBlocksCutoff.lean)

For blocks with abelian defect over a finite field satisfying the
splitting condition, a finite initial segment determines the field,
number of simple modules, defect group and inertial quotient order.
The determination is within that class of blocks.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean proves orbit counts, calculations on the prescribed generating
series, the Newton bound from four widths and the cutoff argument.
The spectral and block-theoretic inputs and exact complexes use the
paper. The main proof uses [the automorphism calculation](../witt-layers/)
and does not use the conditional comparison in
[the paper on cyclic marks](../marked-layers/).

[Build and replay](../../standalone/block-invariants/) · 13 modules in the lists below · 78 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [pt-short](../../standalone/block-invariants/checks/pt-short-axioms.lean) | [List](../../standalone/block-invariants/evidence/pt-short-modules.list) | `CommutingLifts.PointedBlocks.Orbit.prime_exists`, `CommutingLifts.PointedBlocks.Series.fill_bound`, `CommutingLifts.PointedBlocks.Recovery.cutoff` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/block-invariants/), run

~~~sh
python3 examples/odd_layers.py
~~~
