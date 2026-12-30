<!-- 407 additive -->
# Ordered cancellation for finite group readouts and the prime-square obstruction

[PDF, 14 pages](paper.pdf) · [TeX](paper.tex) · [Lean](../../standalone/tensor-prices/extension/formal/ScalarCriterion.lean) · [Lean dependencies](../../standalone/tensor-prices/comparison/)

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

For which finite groups does every family of homomorphisms to the
group turn balanced letter counts into freely cancelling words?
The criterion is squarefreeness of the order, also for the uniform
power bound on scalar correlations. For abelian targets it suffices
to test surjections from the cube.

For each prime, a specific full digit table has an obstruction
of order p that disappears on every proper subfamily. The paper
computes the integral images for all column selections. It also
gives sum games with a perfect tensor-product strategy and a
quantitative gap for all Schmidt states.

## Verification and reproduction

See [the extension](../../standalone/tensor-prices/extension/) for the exact formal
statements, their scope, the fixed comparison library and replay commands.
Run the finite examples with Python 3.10 or later in this directory.

~~~sh
python3 -B tools/six_columns.py
python3 -B tools/primary_family.py
python3 -B tools/quantum_family.py
for pass in 1 2 3; do pdflatex -halt-on-error paper.tex || exit 1; done
~~~

The last script uses the direct polynomial operation for the
power-lift target H. It checks exponents over the integers modulo
a prime square. The Lean construction for H uses the local change
of answers from G.
