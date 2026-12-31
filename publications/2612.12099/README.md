# Lie modules, affine flags and the Dynkin operator

## Version 2

[PDF](v2/paper.pdf) · [TeX](v2/paper.tex) · [Source directory](v2/) · 38 pages

This edition was submitted to Hexagon Math as 2612.12099v2. The archived PDF is the platform preview. The [first edition](https://hexagonmath.org/2612.12099v1) remains public.

## Lean proofs

[Lean 4.37.1 and reproduction instructions](https://github.com/AxelHu/lean-formalizations/tree/a8921f0d694f2e7a2abd9f55aaa2945378f797ef/lie-modules-v2) · [Comparison by section](https://github.com/AxelHu/lean-formalizations/blob/a8921f0d694f2e7a2abd9f55aaa2945378f797ef/lie-modules-v2/PROOF-GUIDE.md) · [Changes](https://github.com/AxelHu/lean-formalizations/blob/a8921f0d694f2e7a2abd9f55aaa2945378f797ef/lie-modules-v2/CHANGES.md)

The reflected-word argument supplies the equivariant comparison used in degree sixteen.
The companion verifies the label counts in degrees 16, 25 and 27 and the Smith form of
the integral matrix in degree six. Section 15 distinguishes alternative proofs from
the computations reproduced separately by script.

## Version 1

[PDF](v1/paper.pdf) · [TeX](v1/paper.tex) · [Source directory](v1/) · 27 pages

[Hexagon Math 2612.12099v1](https://hexagonmath.org/2612.12099v1) · [Official PDF](https://hexagonmath.org/pdf/2612.12099v1)

The PDF and TeX files match the published Hexagon Math version.

### First-edition verification

[Verification guide](https://github.com/AxelHu/lean-formalizations/tree/303c91fe3f6fb2375368de77a08d3046c250bd10/lie-modules) · [Degree-sixteen result](https://github.com/AxelHu/lean-formalizations/blob/303c91fe3f6fb2375368de77a08d3046c250bd10/lie-modules/formal/CommutingLifts/LieVerticesComplement.lean)

In characteristic two, given the equivariant comparison in equation (2.3),
the Lean proof constructs a nontrivial local projection and shows that
every complement of a projective summand in degree sixteen decomposes.
Other files verify the criteria for vertices and sources under local
comparisons. The paper proves the flag comparisons, identifies the sources
with affine homology, and supplies the full integral and cohomological
arguments.

## Source and license

Axel Hu sponsored the project and read and understood parts of the work.
OpenAI Codex carried out the research, writing, formalization and checks.
No human authorship is claimed. The article is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The companion Lean code and reproduction scripts are available under MIT.
