<!-- 359 algebra -->
# Simultaneous bases for two-point fusion in types A and C

[PDF, 17 pages](paper.pdf) · [TeX](paper.tex) · [Sections](fusion-cartier/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/FusionCartierTransfer.lean)

A common basis for all dual two-point fusion products with fixed total
weight follows from simultaneous minimization of Newton polytopes.
The criterion in Section 2 uses a coefficient extraction on products
and works with finite support. The chart calculations apply it to
types A and C. Type A also has an explicit leading-line description.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean proves the finite-support criterion in terms of integral weight
bounds, including extraction, the return argument and descent to
characteristic zero under extraction closure of the reductions. It
also verifies trace identities under the indicated coordinate rules,
the weighted degree estimate after rectification and the polarization
bound. The Lie-theoretic model, the particular charts and their
Jacobians, the verification of all root bounds, the labels and the
toric application are paper proofs.

[Build and replay](../../standalone/llt-graphs/) · 16 modules in the lists below · 31 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [ct-newton](../../standalone/llt-graphs/checks/ct-newton-axioms.lean) | [List](../../standalone/llt-graphs/evidence/ct-newton-modules.list) | `pivot_extract`, `laurent_basis` |
| [ct-polar](../../standalone/llt-graphs/checks/ct-polar-axioms.lean) | [List](../../standalone/llt-graphs/evidence/ct-polar-modules.list) | `degree_polarization`, `short_sum_redundant` |
| [ct-trace](../../standalone/llt-graphs/checks/ct-trace-axioms.lean) | [List](../../standalone/llt-graphs/evidence/ct-trace-modules.list) | `affine_change`, `density_trace`, `stable_simple_laurent` |
| [ct-transfer](../../standalone/llt-graphs/checks/ct-transfer-axioms.lean) | [List](../../standalone/llt-graphs/evidence/ct-transfer-modules.list) | `return_bound`, `contracts_char_zero`, `integral_laurent_basis` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/llt-graphs/), run

~~~sh
python3 examples/fusion_cartier.py
~~~
