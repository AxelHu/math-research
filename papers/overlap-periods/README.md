<!-- 402 algebra -->
# A gcd theorem and arbitrary periods for local unitary overlap

[PDF, 14 pages](paper.pdf) · [TeX](paper.tex) · [Lean](../../standalone/tensor-prices/formal/SquareRepair/Period.lean) · [Reproduction](../../standalone/tensor-prices/)

The powers whose overlaps tend to one satisfy a gcd law. The
ordinary comparison uses odd characteristic, and the two-record
version works in all characteristics. Six-party examples realize
every positive period even with matching flat cut spectra.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

The library proves the gcd estimates and classification of limiting
powers from the stated power bounds. Uniform subtraction for
tensor products, the continuous paths of phases, and the examples
realizing all periods use the paper proof and
[square repair](../square-repair/).



Run `pdflatex -halt-on-error paper.tex` three times in this directory.
