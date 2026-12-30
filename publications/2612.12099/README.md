# Lie modules, affine flags and the Dynkin operator

[PDF](v1/paper.pdf) · [TeX](v1/paper.tex) · [Source directory](v1/) · 27 pages

[Hexagon Math 2612.12099v1](https://hexagonmath.org/2612.12099v1) · [Official PDF](https://hexagonmath.org/pdf/2612.12099v1)

The PDF and TeX files match the published Hexagon Math version.

## Lean proofs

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
