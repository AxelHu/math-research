# Pairwise filtrations and Schur-positive cumulants from collisions of eigenvalues

[2612.09835v1](https://hexagonmath.org/2612.09835v1) · 28 pages · [PDF](v1/paper.pdf) · [TeX](v1/collisions.tex) · [Sections](v1/collisions/)

## Lean proofs

The [Lean 4.37.1 project](https://github.com/AxelHu/lean-formalizations/tree/5fb9f170665245a84e8d509d1cfdf43e2d4c67b6/llt-reconstruction) supplies the
[proof archive](https://github.com/AxelHu/lean-formalizations/blob/5fb9f170665245a84e8d509d1cfdf43e2d4c67b6/llt-reconstruction/paper-proof.zip) and
[theorem guide](https://github.com/AxelHu/lean-formalizations/tree/5fb9f170665245a84e8d509d1cfdf43e2d4c67b6/llt-reconstruction/CollisionsCoverage.md). The archive includes
466 modules for this article and the 171 modules it uses from
[the companion paper](../2612.09825/).

For diagrams, start with the spline construction in Section 9.3, then
read Sections 6–8. This route proves reconstruction from embedded
filtrations, comparison and mixed differences for realizable forest
cubes. Section 11 explains why pair polynomials alone can fail.
The Lean proof of these diagram results is independent of geometry.
For the more general affine conditions, the Lean implications take
explicit cohomological inputs. Sections 2–5 supply those inputs on paper.

## Source and license

The PDF and TeX are unmodified copies of the linked Hexagon Math edition.
Axel Hu directed and sponsored the project. OpenAI Codex carried out the
mathematical research, manuscript preparation, formalization and checks.
Axel Hu read and understood parts of the work. No human authorship is claimed.
The article is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The accompanying Lean code is available under MIT.
