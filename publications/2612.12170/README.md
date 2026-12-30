# Tensor summands of Lie powers and hook multiplicities

[PDF](v1/paper.pdf) · [TeX](v1/paper.tex) · [Source directory](v1/) · 22 pages

[Hexagon Math 2612.12170v1](https://hexagonmath.org/2612.12170v1) · [Official PDF](https://hexagonmath.org/pdf/2612.12170v1)

The PDF and TeX files match the published Hexagon Math version.

## Lean proofs

[Verification guide](https://github.com/AxelHu/lean-formalizations/tree/75789684e96ac9379a6eb14395c36f8c6d90a752/lie-proportions) · [Theorem 1.1 and its hypotheses](https://github.com/AxelHu/lean-formalizations/blob/75789684e96ac9379a6eb14395c36f8c6d90a752/lie-proportions/formal/CommutingLifts/LieProportionsUniversal.lean)

For Theorem 1.1, the Lean proof bounds both missing proportions in word
coordinates using one prime-field idempotent over all field extensions.
It assumes the existence and spanning properties of the generator spaces,
PBW independence of their products and the Witt upper bound. The
multilinear bound uses the classical factorial denominator. The paper
supplies these inputs and the full arguments for multidegrees and hook
multiplicities.

## Source and license

Axel Hu sponsored the project and read and understood parts of the work.
OpenAI Codex carried out the research, writing, formalization and checks.
No human authorship is claimed. The article is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The companion Lean code and reproduction scripts are available under MIT.
