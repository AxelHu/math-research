<!-- 355 algebra -->
# Three colours and the PBW filtration for truncated Weyl modules of type A₂

[PDF, 17 pages](paper.pdf) · [TeX](paper.tex) · [Sections](peterson-jets/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/PetersonJetsFive.lean)

Three evaluation points in type A₂ lead to a formula by root degrees.
For divisible capacities the invariant comparison extends to four
factors. At five and six factors it has a one-dimensional jump in the
alternating component.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean proves the independent alternating vectors under the given basis
and relations. It counts walks using a complement inequality and
checks Bott allowances, remainder data and the packing estimate.
The comparison of invariant sections on the Peterson surface,
cohomological arguments and PBW presentation use the paper. A separate
[overlap method](../endpoint-fusion/) handles arbitrary truncation
for the fusion identification.

[Build and replay](../../standalone/llt-graphs/) · 7 modules in the lists below · 24 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [peterson-bounds](../../standalone/llt-graphs/checks/peterson-bounds-axioms.lean) | [List](../../standalone/llt-graphs/evidence/peterson-bounds-modules.list) | `Seven.independent`, `Five.excess`, `Bott.exception_realized`, `Remainder.no_poles`, `Packing.strict` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/llt-graphs/), run

~~~sh
python3 examples/peterson_jets.py 3 7
~~~

Omit the arguments for the alternating cycle and the example. The program computes ranks modulo 1000003.
