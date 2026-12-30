<!-- 403 algebra -->
# Sharp information bounds for ranks of linear observations

[PDF, 20 pages](paper.pdf) · [TeX](paper.tex) · [Lean](../../standalone/tensor-prices/formal/RankTransport/Extremum.lean) · [Reproduction](../../standalone/tensor-prices/)

The two-parameter rank profile of nearly deterministic linear
observations constrains Hellinger affinity. A mixture of product
laws gives an extremum. We compare the two directions of Rényi
divergence and study the area at the critical slope.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean checks finite profile optimization, the binary replacement,
area bounds under the stated comparison hypotheses and explicit
characteristic-dependent cases. The full analytic and Poisson
arguments use the paper proof.

The [Poisson calculation](../../standalone/tensor-prices/tools/rank_poisson.py)
uses Python and mpmath. The printed approximations are illustrative.

Run `pdflatex -halt-on-error paper.tex` three times in this directory.
