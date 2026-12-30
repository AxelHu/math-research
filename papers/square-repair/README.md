<!-- 401 algebra -->
# Square repair for products of phase tensors

[PDF, 20 pages](paper.pdf) · [TeX](paper.tex) · [Lean](../../standalone/tensor-prices/formal/SquareRepair/Experiment.lean) · [Reproduction](../../standalone/tensor-prices/)

On a fixed connected system of duplicated readouts, with bounded
register dimensions, the two-record comparison has square repair
cost without a logarithmic factor. The ordinary comparison and
higher fixed numbers of records are treated in odd characteristic.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

The formal argument includes weighted assignments, the fair-coin
estimate and simultaneous transport in a finite experiment. See the [twelve selected results](../../standalone/tensor-prices/Selections.lean).
The passage from local unitary overlap to this experiment, the
coarse and fine lifts, and the exact phase refactorization use the
manuscript and the [main paper](../tensor-prices/). The weighted
rank selection attributed to Dot is proved again here.



Run `pdflatex -halt-on-error paper.tex` three times in this directory.
