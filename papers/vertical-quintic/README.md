<!-- 139 additive -->
# Inseparable reductions of quintic tangents

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/VerticalQuintic.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For a nonlinear parametrization $P$ of the Fermat quintic surface over
a finite extension of $\mathbb Q_2$, let $m$ be the degree of its
tangent map, $H>0$ the degree remaining in reduction in one fixed
coordinate and $2^r$ the residual inseparable degree. With $v(2)=1$
and $P$ normalized, write $w=v(P\wedge P')$ for the vertical
order of the differential, so $0\le w\le r$.

This paper proves $m\ge H$ for **$w<1/4$ or $w>r-1/2$**.
There is no restriction on the ramification index or on common
factors in reduction. Near zero we extract a coefficient over a
ring with nilpotents, using a Wronskian that vanishes before reduction.
At the other end we use the Hasse derivative at the inseparable degree.

This extends the [separable comparison](../divided-quintic/)
and complements the [fourth-root test](../hermitian-normals/).
The middle range is not treated here; the conclusion is for one
source coordinate, not a whole tree of reductions.

## Verification

**Selected checks, not an end-to-end formalization.** The six
[external statements](Statement.lean) check the Hasse multiplier
before and after division by four, the cancellation of primitive
factors in the normal comparison, the extraction over the truncated
ring, the local inequalities with signed orders and the two global
degree counts. The library also checks minor identities, the moving
polar coefficients and scalar normalization. The construction of
the geometric objects, valuation and coefficient models, regularity
and contact analysis are manuscript arguments.

From the repository root after [setup](../../tools/README.md):

~~~sh
set -e
lake build VerticalQuintic
lake env lean -t0 -DwarningAsError=true papers/vertical-quintic/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/vertical-quintic/Audit.lean
lake env leanchecker -v VerticalQuintic
~~~

The audit follows dependencies from every declaration in all
seven local modules and rejects nonstandard axioms. To replay
all imports as well, use `lake env leanchecker --fresh -v VerticalQuintic`.
