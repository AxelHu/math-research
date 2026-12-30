<!-- 400 algebra -->
# Hidden phases and the geometry of tensor prices

[PDF, 249 pages](paper.pdf) · [TeX](paper.tex) · [Lean](../../standalone/tensor-prices/Statement.lean) · [Reproduction](../../standalone/tensor-prices/)

The same geometric prices and absolute permutation moments can
hide a phase difference that first becomes visible at order six and
persists at every positive power. We study reading geometries, costs,
recording, phase equivalence and higher differences. Each part
specifies its own hypotheses.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

The [guide](../../standalone/tensor-prices/notes/formal-scope.md)
maps selected statements in the 807-module core to the nine parts.
The general analytic estimates, full catalyst and continuous-list
results, and portions of the observation and fixed-readout results
use paper proofs. A separate [comparison package](../../standalone/tensor-prices/comparison/)
contains the earlier results on doubled linear codes.

## Companion notes

* [An incidence lemma for an affine list of chords](incidence/)
* [Complete word records at Fermat points](latin/)

[Finite examples](../../standalone/tensor-prices/examples/) include
the checks for the recorded witnesses and small partitions.

The subsequent [square repair theorem](../square-repair/) removes
the logarithmic loss in the bounded-dimension two-record estimate.

Run `pdflatex -halt-on-error paper.tex` three times in this directory.
