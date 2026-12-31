# Entropy on curves and Mahler measure

[PDF](v1/paper.pdf) · [TeX](v1/paper.tex) · [Source directory](v1/) · 16 pages

This article was submitted to Hexagon Math as 2612.13343v1. This PDF is the platform preview pending review.

For the three-map question of Rapaport and Varjú, a single curve through the parameter gives a uniform entropy comparison at all word lengths. For four maps, the distinction between a graph component and the full zero set of a word equation changes the answer. Section 11 explains how two equations recover all the graph partitions.

## Lean proofs

[Proof guide, sources and verification commands](https://github.com/AxelHu/lean-formalizations/tree/b90d5e0b808c8de3583f5b9d90cdb86a5e84c45f/mahler-curves) · [Three maps](https://github.com/AxelHu/lean-formalizations/blob/b90d5e0b808c8de3583f5b9d90cdb86a5e84c45f/mahler-curves/formal/MahlerCurves/Question.lean) · [Four maps](https://github.com/AxelHu/lean-formalizations/blob/b90d5e0b808c8de3583f5b9d90cdb86a5e84c45f/mahler-curves/formal/WordComponents/Counterexample.lean) · [Integer certificate](https://github.com/AxelHu/lean-formalizations/blob/b90d5e0b808c8de3583f5b9d90cdb86a5e84c45f/mahler-curves/check.py)

The quantitative upper bounds in Lean 4.29.0 use the Gaussian sum estimate of Letwin, Reis and Rothvoss as an explicit input. The selection, the initial exact range, the whole-equation counterexample and the two-equation partition argument are independent of this estimate. The many-column and fixed-field results and the sharpness examples are proved in the paper.

## Source and license

Axel Hu sponsored the work and read and understood part of it. OpenAI Codex carried out the research, writing, formalization and checks. No human authorship is claimed. The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The companion code is available under MIT, with upstream notices retained.

