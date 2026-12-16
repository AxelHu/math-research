<!-- 135 additive -->
# A fourth-root test for quintic tangents

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/HermitianNormals.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Let $m$ be the Plücker degree of the tangent map of a nonlinear
parametrization of the Fermat quintic surface over a finite extension
of $\mathbb Q_2$. For any choice of source coordinates, let $H$ denote
the degree that remains after reduction and removal of common factors.

If the ramification index is **not divisible by sixteen**, then
$m\ge H$. In particular, with good reduction the total vanishing order
of the differential of a degree $h$ parametrization is at most $h-2$.
This treats a new ramification range beyond
[the first tangent estimate](../quintic-tangents/). The comparison
is for one reduction, not a sum over all components of a reduction tree.

The argument takes a fourth root of a projection of the tangent
matrix. Interpolation over a truncated valuation ring preserves
the degree of a normal column. A single polar identity then gives
two simultaneous contact counts on the Hermitian special fiber.

## Verification

**Selected checks, not an end-to-end formalization.** The four
[external statements](Statement.lean) check simultaneous correction
of the row equations under the supplied pivot and surjectivity
hypotheses, projection through the critical degree, the local
divisibility at a marked point and the final comparison from the
geometric counts. Other modules check alternating products, a
multiplier dimension test, the frame identities and numerical bounds.
The bundle arguments, valuation and polynomial models, construction
of the interpolating evaluation maps and global geometric estimates
are manuscript arguments.

From the repository root after [setup](../../tools/README.md):

~~~sh
set -e
lake build HermitianNormals
lake env lean -t0 -DwarningAsError=true papers/hermitian-normals/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/hermitian-normals/Audit.lean
lake env leanchecker -v HermitianNormals
~~~

The audit scans the six local modules of this paper and two imported
modules from [QuinticTangents](../../formal/QuinticTangents/). It
traverses dependencies and rejects extra axioms. For a clean replay
including dependencies use `lake env leanchecker --fresh -v HermitianNormals`.
