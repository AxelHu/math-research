<!-- 360 algebra -->
# Extremal degrees in truncated Weyl modules, fusion and LLT polynomials

[PDF, 15 pages](paper.pdf) · [TeX](paper.tex) · [Sections](jet-top/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/JetTopDetection.lean)

The highest stable degree has the same character in the balanced fusion
product, the truncated Weyl module and the normalized LLT polynomial.
The rule is multiplicity-free and records disappearance on small
alphabets. The fusion test also applies to unbalanced lists.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean treats the one-row deletion and detection argument, the matching
and determinant tests and the polarized Newton interpolation identities.
Construction and identification of the actual representations, the
alternating tensors, reconstruction, the cumulant application and the
geometric arguments use the paper.

[Build and replay](../../standalone/llt-graphs/) · 17 modules in the lists below · 24 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [jt-detection](../../standalone/llt-graphs/checks/jt-detection-axioms.lean) | [List](../../standalone/llt-graphs/evidence/jt-detection-modules.list) | `trim_top`, `balanced_cut`, `row_zero` |
| [jt-matching](../../standalone/llt-graphs/checks/jt-matching-axioms.lean) | [List](../../standalone/llt-graphs/evidence/jt-matching-modules.list) | `Match.prefix_iff`, `Match.prefix_classification`, `Match.classify` |
| [jt-newton](../../standalone/llt-graphs/checks/jt-newton-axioms.lean) | [List](../../standalone/llt-graphs/evidence/jt-newton-modules.list) | `Tensor.top_coefficient`, `Tensor.newton_adjacent`, `Tensor.newton_extreme` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/llt-graphs/), run

~~~sh
python3 examples/jet_top_check.py 14 14 60
~~~

The three arguments bound the sizes for the leading LLT terms, the pair comparisons and the two parameters of the radial identity.
