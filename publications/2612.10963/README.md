# One contracting word and critical Hausdorff gauges

[2612.10963v1](https://hexagonmath.org/2612.10963v1) · 54 pages · [PDF](v1/paper.pdf) · [TeX](v1/paper.tex)

When can products of random matrices have arbitrarily small norm along
almost every path? For i.i.d. invertible matrices with zero top exponent
and a second logarithmic moment, it suffices to find one strictly
contracting word in the support. The paper computes the excursion
constants and applies them to affine measures, limiting flags and
distance distributions. Section 24 quantifies the entropy lost when
different words represent the same transformation.

## Lean proofs

The [Lean 4.29.0 companion](https://github.com/AxelHu/lean-formalizations/tree/d71fd038a8018d42dad7ba4fca2e4c472f2e9014/critical-gauges)
contains the proof sources, the six reproduction scripts and the audit.
The [proof guide](https://github.com/AxelHu/lean-formalizations/blob/d71fd038a8018d42dad7ba4fca2e4c472f2e9014/critical-gauges/formal/README.md)
lists the entry points and hypotheses. Read it alongside Section 18.2
and the [comparison of arguments](https://github.com/AxelHu/lean-formalizations/blob/d71fd038a8018d42dad7ba4fca2e4c472f2e9014/critical-gauges/formal/Concordance.md).

The general word and gauge theorems take explicit inputs from random
matrix theory and probability. The separation argument follows the
second proof in Section 20. The entropy formalization includes the
sliding-window bounds for semigroups. For the Cantor example, the
common null carrier and the distance estimates are independent of the
projection theorem used for exact dimension.

The pressure expansions, the determinant classification, the sharpness
examples and two-run formula in Section 24, and the last finite-smoothness
extension have paper proofs.

## Source and license

The PDF and TeX are unmodified copies of the linked Hexagon Math edition.
Axel Hu sponsored the project and read and understood parts of the work.
OpenAI Codex carried out the research, writing, formalization and checks.
No human authorship is claimed. The article is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The Lean code and reproduction scripts are available under MIT.
