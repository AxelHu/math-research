<!-- 351 algebra -->
# Balanced fusion products and LLT polynomials

[PDF, 16 pages](paper.pdf) · [TeX](paper.tex) · [Sections](fusion/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/BalancedFusionSeparation.lean)

Split a partition by rounding each half-row up and down. The fusion
filtration of the resulting pair is the LLT filtration of two aligned
diagrams, in that order. Alternation on the extra vertical strip reduces
the unequal case to the square.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

On the spline grid, the Lean proof isolates the alternating contribution
of a strip and proves a rank bound under the stated eligibility and size
conditions. The geometric proof for a square, passage to the current
module, character formulas and duality are proved in the text. See also
the [rule for two arbitrary factors](../fusion-characters/).

[Build and replay](../../standalone/llt-graphs/) · 6 modules in the lists below · 10 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [bf-strip](../../standalone/llt-graphs/checks/bf-strip-axioms.lean) | [List](../../standalone/llt-graphs/evidence/bf-strip-modules.list) | `Strip.nonzero`, `Row.degree`, `Row.independent`, `Row.rank_le` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/llt-graphs/), run

~~~sh
python3 examples/fusion_rules.py
python3 examples/fusion_vertical.py
~~~
