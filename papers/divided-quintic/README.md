<!-- 137 additive -->
# A divided derivative on the Fermat quintic

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/DividedQuintic.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Let $m$ be the Plücker degree of the tangent map of a nonlinear
parametrization on the Fermat quintic surface over a finite extension
of $\mathbb Q_2$. In a given source coordinate let $H$ be the degree
remaining in reduction after cancellation of common factors.

If the remaining parametrization is **nonconstant and separable**, then
$m\ge H$, for arbitrary ramification. In particular, with good separable
reduction the total vanishing order of the differential of a degree $h$
parametrization is at most $h-2$. The estimate is for one reduction,
not the sum over a tree. It complements the
[fourth-root test](../hermitian-normals/), which allows inseparable
reduction but restricts the ramification index.

Dividing a derivative of the tangent matrix by four lets one recover
a coefficient class after reduction. A mixed term survives in one
coordinate, but disappears from the calculation in another. The resulting
fourth-power ratio controls local contacts on the Hermitian surface.

## Verification

**Selected checks, not an end-to-end formalization.** The six
[external statements](Statement.lean) check the coefficient rule,
the mixed term, the fourth-power ratio from the binary splitting and
chart identities, cancellation at a double zero, and the two final
degree comparisons from finite order counts. Other modules check the
Wronskian divisibility and degree test, the change of frame, and further
local identities and inequalities. The bundle geometry, the valuation
and rational function models, the construction of the charts, the
classification of local cases and the geometric inputs to the counts
are manuscript arguments.

From the repository root after [setup](../../tools/README.md):

~~~sh
set -e
lake build DividedQuintic
lake env lean -t0 -DwarningAsError=true papers/divided-quintic/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/divided-quintic/Audit.lean
lake env leanchecker -v DividedQuintic
~~~

The audit checks all seven local modules, traverses dependencies and
rejects extra axioms. For a clean replay including dependencies use
`lake env leanchecker --fresh -v DividedQuintic`.
