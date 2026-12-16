<!-- 141 additive -->
# Two scales for quintic tangents

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/QuinticScales.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Let $P$ be a nonconstant parametrization of degree $H$ on the Fermat
quintic surface over a finite extension of $\mathbb Q_2$. Suppose its
image is not a line and the parametrization has good reduction in
some source coordinate. The degree of its tangent-line map is **at
least $H$**, with no bound on the ramification index or the inseparable
degree of the reduction. Equivalently the zeros of the differential
in characteristic zero have total order at most $H-2$.

We consider two parameter increments. In the first variation of the
fourth power, one makes the quadratic and quartic terms tie, the other
makes the linear and quadratic terms tie. Their plane variations admit
the same kernel. This gives a pair of contact estimates whose signed
orders can be summed.

This complements the [comparison for vertical derivatives](../vertical-quintic/).
It does not settle how to add contributions from different components
in bad reduction.

## Verification

**Selected checks, not an end-to-end formalization.** The library
verifies the two binomial expansions before reduction, a lowest-bit
coefficient test, the three polar contractions, the common-kernel
argument, the polynomial comparison with coprime weights and the
degree inequalities. It also proves signed order inequalities, the
arithmetic of the single- and double-zero cases and the final divisor
sums in both cases of the theorem. The geometry, valuation and
regularity arguments, construction of the residual data, and flag
classification remain manuscript proofs.

From the repository root after [setup](../../tools/README.md):

~~~sh
set -e
lake build QuinticScales
lake env lean -t0 -DwarningAsError=true papers/quintic-scales/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/quintic-scales/Audit.lean
lake env leanchecker -v QuinticScales
~~~

The audit follows dependencies from all declarations in the seven local
modules. To replay external imports as well, use
`lake env leanchecker --fresh -v QuinticScales`.
