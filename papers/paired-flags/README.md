<!-- 354 algebra -->
# Truncated Weyl modules and ordered matchings in type A

[PDF, 19 pages](paper.pdf) · [TeX](paper.tex) · [Sections](paired-flags/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/PairedFlagsMatching.lean)

When the width is at most twice the truncation order, the balanced
fusion product realizes the truncated Weyl module. A filtration by
ordered matchings controls the internal terms of a complex on subsets.
Section 10 gives the graded formula, including the common-height
specialization with Gaussian coefficients.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean verifies the Newton column identities and reduction, the matching
conditions, the scalar recurrence and adjacent endpoint identities for
two and three pairs. The identification of the actual graded spaces,
homological estimates and comparison to the path sum use the text.
See also the [direct transfer proof](../truncated-flags/) for the first
two truncations.

[Build and replay](../../standalone/llt-graphs/) · 10 modules in the lists below · 19 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [paired-match](../../standalone/llt-graphs/checks/paired-match-axioms.lean) | [List](../../standalone/llt-graphs/evidence/paired-match-modules.list) | `Matching.telescopes`, `Newton.reduce_normalized`, `Newton.survives` |
| [column-endpoint](../../standalone/llt-graphs/checks/column-endpoint-axioms.lean) | [List](../../standalone/llt-graphs/evidence/column-endpoint-modules.list) | `Walk.commutes`, `Endpoint.braid`, `Endpoint.three` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/llt-graphs/), run

~~~sh
python3 examples/paired_flags.py 5 17
python3 examples/column_complex.py 6 15
~~~

The second program independently checks the earlier special range with at most three paired columns or one constant side. Shorter runs use `4 10` and `4 9`, respectively.
