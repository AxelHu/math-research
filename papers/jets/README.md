<!-- 387 algebra -->
# First jets of points on a threefold in characteristic two

[PDF, 26 pages](paper.pdf) · [TeX](paper.tex) · [Sections](jets/) · [Lean](../../standalone/commuting-matrices/formal/CommutingLifts/RamifiedTest.lean)

In characteristic two a divided Hessian obstructs lifting a tangent
vector with the point over a mixed-characteristic valuation ring.
The paper gives a ramification test and examples on a single support
with unbounded drops in tangent dimension.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean checks the framed parity formula, an integral obstruction,
the examples in lengths 8 and 12, the divided pairing, the tensor
identity and the weighted test with the stated presentation and
coefficient hypotheses. Geometry, the reduction to that presentation,
finite flat transfer and the local scheme statements use the paper.

[Build and replay](../../standalone/commuting-matrices/) · 23 modules in the lists below · 39 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [jets](../../standalone/commuting-matrices/checks/jets-axioms.lean) | [List](../../standalone/commuting-matrices/evidence/jets-modules.list) | `Jets.quotient_parity`, `Jets.eight`, `Jets.twelve`, `Jets.intrinsic`, `Jets.witt_weight`, `Jets.ramified_test` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/commuting-matrices/), run

~~~sh
python3 examples/jets.py
python3 examples/jet_local.py
python3 examples/ramified.py
~~~

The calculations check integer elementary divisors, tangent data
and the ramified example of length 96, respectively.
