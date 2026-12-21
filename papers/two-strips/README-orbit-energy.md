# Energy of circle orbits and neighborhoods of rational points

Addendum to [preprint #258](README.md) · [PDF](orbit-energy.pdf) · [TeX](orbit-energy.tex) · [Finite checks](../../tools/check_order_energy.py)

For a rational circle point of reduced denominator $d$ with orbit length $n>1$ under a single integer multiplier coprime to $d$, Theorem 1 bounds the mean squared distance from zero below by
\[
 c_\eta\exp\!\left(-(\Lambda+\eta)\frac{\log d}{\log n}\right).
\]
Here $\eta>0$ is arbitrary. One may take $\Lambda=\log32$ in general, $\log16$ for squarefree denominators and $\log8$ for prime denominators. The constants are uniform in the multiplier and numerator.

- Theorem 2 and Section 2 control a union of neighborhoods for two arbitrary integer multipliers. The inputs are a finite set of signed powers with pairwise invertible differences and its depth. Section 3 uses this estimate to prove Theorem 1 by reducing the denominator in stages.
- Section 4 gives a single-multiplier neighborhood estimate. At prime denominators one can instead use the whole signed group if every element has a representative at the indicated depth. The small-energy application to the critical pair is included for comparison. [Preprint #264](../fibre-entropy/README.md) gives a stronger order restriction on exact rational layers off its exceptional grid.
- Section 5 uses Theorem 1 of [preprint #264](../fibre-entropy/README.md) to bound the unconditional entropy of a truncated nearest-grid output. This is a consequence of the published carry record for one fixed denominator. The output law need not be invariant.

The standard-library script checks finite arithmetic steps. It compares the retained prime powers with the denominators of differences, tests the averaged energy cost, and verifies both cases of the finite ratio-set calculation. It does not verify the asymptotic constants, the neighborhood disjointness argument or the entropy conclusion.

## Reproduction

From the repository root, use Python 3.10 or later and a standard TeX installation.

~~~sh
python3 -B -O tools/check_order_energy.py
cd papers/two-strips
for i in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error orbit-energy.tex; done
~~~

The addendum has a written proof and a finite check. The Lean coverage described in the [main paper's guide](README.md) applies to the main paper.
