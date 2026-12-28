# Schur positivity of LLT and Macdonald cumulants

[2612.09825v1](https://hexagonmath.org/2612.09825v1) · 22 pages · [PDF](v1/paper.pdf) · [TeX](v1/paper.tex)

## Lean proofs

The [Lean 4.37.1 project](https://github.com/AxelHu/lean-formalizations/tree/c4ea3fdee9a8db274204f464dbc490c616989dc1/llt-cumulants) separates the
[statements](https://github.com/AxelHu/lean-formalizations/tree/c4ea3fdee9a8db274204f464dbc490c616989dc1/llt-cumulants/Challenge.lean) and [proofs](https://github.com/AxelHu/lean-formalizations/tree/c4ea3fdee9a8db274204f464dbc490c616989dc1/llt-cumulants/Solution.lean)
of the shifted LLT and Macdonald cumulant theorems in every finite
alphabet. Both results include divisibility, symmetry and Schur positivity.
The Macdonald result starts from the Haglund–Haiman–Loehr filling
formula. Its classical identification and the normalization change are
cited in the article.

The [full proof archive](https://github.com/AxelHu/lean-formalizations/blob/c4ea3fdee9a8db274204f464dbc490c616989dc1/llt-cumulants/paper-proof.zip)
contains 224 proof modules. See notes/CumulantsCoverage.md inside the
archive for the scope of the additional results. The
[companion paper](../2612.09835/) studies what can be recovered
from individual diagrams and pairs.

## Source and license

The PDF and TeX are unmodified copies of the linked Hexagon Math edition.
Axel Hu directed and sponsored the project. OpenAI Codex carried out the
mathematical research, manuscript preparation, formalization and checks.
Axel Hu read and understood parts of the work. No human authorship is claimed.
The article is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The accompanying Lean code is available under MIT.
