<!-- 166 geometry -->
# Exceptional directions and pinned distances of analytic images

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/ProductFibres.lean) · [Audit](Audit.lean)

Let $Y$ be a real analytic image in $\mathbb R^m$ of a finite product
of self-similar sets, of Hausdorff dimension $t>1$. For **any strictly
convex norm real analytic off the origin**,

$$
\dim_{\rm H}\{p\in\mathbb R^m:
\mathcal L^1(\{\|p-y\|:y\in Y\})=0\}\le m-\lceil t\rceil .
$$

For affine images there are no exceptional pins at all. For nonlinear
images the bound is sharp for Euclidean distance at every real $t$,
including integers. There is also a statement on the essential supremum
of sphere-intersection dimensions, and a regularity criterion for an
individual pin.

For products of self-similar **measures** the corresponding distance
law is absolutely continuous outside the same dimension bound, with
exact dimensional conditionals of dimension $t-1$ for the image law.
The scalar projection result separates countably many exact-label
obstructions from a residual set of directions of Hausdorff dimension
zero. There are no separation, rotation or arithmetic assumptions on
the systems.

The argument combines [product dimension formulas](../resonant-clocks/)
and the [single-system band method](../rotation-bands/). The integer
sharpness examples use [null projections](../gaussian-pins/).

## Verification

The [slicing statements](SlicingStatement.lean) verify the upper
Hausdorff dimension bound on distance fibres at Lebesgue-almost every
radius for **every fixed pin**, including a Lipschitz norm different
from the ambient norm. This uses the integrated Hausdorff cover argument
from [conditional convolution](../conditional-powers/) and does not
assert that a given pin has a positive-length distance set.


**Selected parts only.** Lean checks countability of the linear tests,
frame invariance, the rounding and two-scale mass estimates, lifted
net decay, a finite entropy restoration inequality and its rank
calculation. The geometric arguments checked include analytic
continuation through a pin along arcs, vanishing of the leaf
differential at a preimage, strict convexity arguments, the Hausdorff
dimension bound for countable Lipschitz charts over a product and
the identities for the sharpness patch. The absolute continuity and
dimension theorems are manuscript proofs, not end-to-end Lean results.

From the repository root:

```sh
lake build ProductFibres
lake env leanchecker --fresh ProductFibres
lake env lean -t0 -DwarningAsError=true papers/product-fibres/Audit.lean
lake env lean -t0 -DwarningAsError=true papers/product-fibres/SlicingStatement.lean
```
