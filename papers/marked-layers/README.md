<!-- 379 algebra -->
# Cyclic marks and functorial equivalence of blocks

[PDF, 20 pages](paper.pdf) · [TeX](paper.tex) · [Sections](marked-layers/) · [Lean](../../standalone/block-invariants/formal/CommutingLifts/MarkedLayersCounts.lean)

The character test keeps the action on extensions of local simples.
Section 2 gives a direct rank obstruction for Galois conjugate blocks.
Section 8 constructs functorially equivalent blocks with different
fusion systems, including two groups of order 9,408.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean checks the finite algebra and counts in the obstruction,
the power operations, cyclic generation and projection calculations,
the integral matrix bound and simultaneous conjugators in the binary
example. Block and vertex theory, the categorical proofs and their
character interpretation use the paper. The numerical weight input
for the conditional comparison is identified separately. Neither
the rank obstruction nor the pair of order 9,408 uses it.

[Build and replay](../../standalone/block-invariants/) · 11 modules in the lists below · 100 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [tw-marks](../../standalone/block-invariants/checks/tw-marks-axioms.lean) | [List](../../standalone/block-invariants/evidence/tw-marks-modules.list) | `CommutingLifts.MarkedLayers.Twist.regular`, `CommutingLifts.MarkedLayers.Frobenius.solution`, `CommutingLifts.MarkedLayers.Small.uniform` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/block-invariants/), run

~~~sh
python3 examples/cyclic_marks.py
~~~
