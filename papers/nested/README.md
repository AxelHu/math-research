<!-- 388 algebra -->
# Generalized Haiman ideals with one smaller multiplicity

[PDF, 13 pages](paper.pdf) · [TeX](paper.tex) · [Sections](nested/) · [Lean](../../standalone/curve-flags/formal/CommutingLifts/NestedIdealsAppend.lean)

One point has multiplicity a, the rest have common multiplicity h ≥ a.
The paper proves the product and freeness statements over arbitrary
commutative rings and the two series identities over the complex numbers.
The interpolation input is in [the plane polygraph paper](../incidence/).

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean proves the forward compatibility conditions for words with
and without repeated selections, and the length step for candidate
membership and linear independence in Section 4. It allows zero
divisors, assuming the previous table, its diagonal formula and its
earlier zero entries. The reverse inclusion, counting, full induction
and Hilbert scheme arguments use the paper.

[Build and replay](../../standalone/curve-flags/) · 16 modules in the lists below · 16 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [nested-basis](../../standalone/curve-flags/checks/nested-basis-axioms.lean) | [List](../../standalone/curve-flags/evidence/nested-basis-modules.list) | `CommutingLifts.NestedIdeals.compatible_repeated`, `CommutingLifts.NestedIdeals.compatible_injective`, `CommutingLifts.NestedIdeals.Stage.length_step` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/curve-flags/), run

~~~sh
python3 examples/nested.py
~~~

Finite polynomial calculations for selected multiplicity lists and degree bounds.
