<!-- 133 additive -->
# Tangent degrees on the Fermat quintic at two

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/QuinticTangents.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Let a nonlinear degree $h$ map from the projective line to the Fermat
quintic surface be defined over a finite extension of $\mathbb Q_2$.
Write $m$ for the Plücker degree of the tangent map. In any choice of
source coordinates, reduce the parametrization modulo the maximal
ideal and cancel the common factor. Let $H$ be the resulting degree.

- If the extension is unramified, $5m\ge6H$.
- If its ramification index is not a multiple of four, $15m\ge17H$.
- If $H>h/2$, the reduction cannot be a line, with no ramification
  restriction.

Thus with unramified good reduction the sum of the vanishing orders
of the differential is at most $4h/5-2$. The method uses a family
of quartic syzygies and their simultaneous lifting obstruction. It
allows inseparable reduction and does not assume good reduction of
the tangent map. This is a bound for **one reduction at a time**,
not a bound in terms of the sum of degrees on a reduction tree.

## Verification

**Selected checks, not an end-to-end formalization.**
The [four external statements](Statement.lean) verify the
polynomial line test, coefficient projection through the critical
degree, polar cross-elimination and the final numerical implication
from the geometric degree inequalities. The library also checks
the fourth-power defect, the rank-loss estimate, the characteristic-two
identities for both support sizes and the order comparison at common
zeros. The geometric reduction, integral lattices, bundle splitting,
realization of the coefficient hypotheses and valuation estimates
are manuscript arguments.

From the repository root after [setup](../../tools/README.md):

~~~sh
set -e
lake build QuinticTangents
lake env lean -t0 -DwarningAsError=true papers/quintic-tangents/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/quintic-tangents/Audit.lean
lake env leanchecker -v QuinticTangents
~~~

The audit scans all six local modules including the entry point,
traverses dependencies and rejects extra axioms. For a clean replay
including dependencies use `lake env leanchecker --fresh -v QuinticTangents`.
