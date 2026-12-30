<!-- 381 algebra -->
# Lifting partially commuting matrices modulo the square of a prime

[PDF, 18 pages](paper.pdf) · [TeX](paper.tex) · [Sections](graphs/) · [Lean](../../standalone/commuting-matrices/formal/CommutingLifts/Forest.lean)

For which graphs do systems of matrices commuting along the edges
always lift from the prime field to the integers modulo the square
of the prime? The answer depends on the prime. The
[companion paper on triples](supplement/) gives a separate
finite certificate for the triangle in characteristic two.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean covers the two trace identities in characteristic two,
the six-edge table, lifting triples across square-zero extensions
and the lifting theorem on finite forests in characteristic two.
The negative examples, classification and counting results use
the papers.

[Build and replay](../../standalone/commuting-matrices/) · 36 modules in the lists below · 22 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [six-edges](../../standalone/commuting-matrices/checks/six-edges-axioms.lean) | [List](../../standalone/commuting-matrices/evidence/six-edges-modules.list) | `Certificate.checked`, `trace_identity`, `lift_three`, `lift_witt`, `lift_mod_four` |
| [forests](../../standalone/commuting-matrices/checks/forests-axioms.lean) | [List](../../standalone/commuting-matrices/evidence/forests-modules.list) | `Tensor.tensor_trace`, `Network.acyclic_cuts`, `lift_forest` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/commuting-matrices/), run

~~~sh
python3 examples/check.py
~~~

This independent calculation checks the six-edge cancellation table by renaming indices, in every size.
