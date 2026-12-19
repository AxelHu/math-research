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

The [frame statement](FrameStatement.lean) proves Lemma 3.1 directly
for products of the invariant probability laws. The two inputs from
the dimension theory are the almost sure log-ball limits of the
linear projections and lower semicontinuity. Limits of frames are
taken in the ordinary operator norm, with invertible limit. See the
[proof and the two-scale refinement](FramesAndCaps.md).
The [two-scale statement](TwoScaleStatement.lean) uses the cited
one-scale estimates and proves the simultaneous mass bound with
the original radii. It derives the stopped partition and its frame
bounds directly from the probability equations.

The [finite partition extension](ScalePartitions.md) allows arbitrary
priorities and nonnegative layer widths after choosing a single
retained measure. It uses the cited one-scale and dimension inputs
for every target, including slightly larger admissible exponents.
The [independent statements](PartitionStatement.lean) give the
mass bound and the estimate for the rapidly decaying pair kernel
under those hypotheses.

The [slicing statements](SlicingStatement.lean) verify the upper
Hausdorff dimension bound on distance fibres at Lebesgue-almost every
radius for **every fixed pin**, including a Lipschitz norm different
from the ambient norm. This uses the integrated Hausdorff cover argument
from [conditional convolution](../conditional-powers/) and does not
assert that a given pin has a positive-length distance set.


**Geometry of the sharp Euclidean examples.** Lean verifies the
stereographic patch's exact chord formula, its upper and lower
distance estimates on bounded sets, and the two-sided Lipschitz
estimates of the radial patch when the radius belongs to [1,2].
The actual image has the same Hausdorff dimension as its parameter
set. For every pin perpendicular to the supporting subspace, its
distance set is contained in a Lipschitz image of the null radius
set, and the permitted exceptional pins have dimension at least the
codimension of that subspace. Integrated slicing and the existing product-cover bound also prove
exact product dimension for the radial set times a Euclidean cube.
These facts combine for the actual radial cube construction,
including any null radial input of dimension one. For every real `0 < δ < 1` Lean now constructs the
actual two-map compact radial Cantor set in [1,2], proves it null
with dimension exactly δ, and joins it with the radial cube
construction. The radial stereographic parametrization with any
continuous linear coordinate embedding is real analytic on the entire
parameter space. Producing the integer-dimensional null projection
of dimension one, and proving the general exceptional-set upper
bound, are still separate.

**Selected parts only.** Lean checks countability of the linear tests,
frame invariance, the two-scale restriction of actual measures, lifted
net decay, a finite entropy restoration inequality and its rank
calculation. The geometric arguments checked include analytic
continuation through a pin along arcs, vanishing of the leaf
differential at a preimage, strict convexity arguments, the Hausdorff
dimension bound for countable Lipschitz charts over a product and
the identities for the sharpness patch. In the affine case Lean also proves
that if all these directional derivatives vanish on an open source ball,
the entire image of the leaf-direction subspace is zero. A leaf with
nonzero affine image therefore has a nonflat direction. The absolute continuity and
dimension theorems are manuscript proofs, not end-to-end Lean results.

**External pin charts.** Lean verifies the actual Jacobian of the
paired norm equations: in the eliminated pin coordinates the
derivative rows are differences of norm derivatives evaluated on the
chosen pin directions. It constructs the local implicit function from
an invertible partial derivative, makes the local graph Lipschitz,
selects a countable cover and proves that the image of each family of
regular zeros has Hausdorff dimension at most the number of free pin
coordinates when the external parameter set has dimension zero.
This includes a fixed test plane via a singleton parameter set.
Given adequate dimension of the span of actual normal differences,
Lean now selects independent rows and actual eliminated pin directions,
obtains an identity Jacobian before perturbation, and chooses all
anchor points in a prescribed dense set while preserving invertibility.
The separate dual-normal lemma rules out positive-dimensional
relatively open affine patches in the image of smooth norming
functionals. An immersed smooth normal patch now has an affine span with
strictly more dimensions than the patch: otherwise its projection to
a hypothetical low-dimensional affine span would be a local
diffeomorphism, contradicting the dual-normal lemma.
For the Euclidean norm the normal map on a sphere is the scaled
linear Riesz embedding of the immersed sphere patch, so Lean obtains
the full independent-normal rank and dense-anchor witness in this
case. For a smooth strictly convex norm, the actual derivative
is the supporting functional by Hahn--Banach and differentiability;
the resulting normal map on an injectively parametrized sphere patch
is injective. A verified local constant-rank argument proves that any
C¹ injection on an open finite-dimensional patch has injective
differential somewhere. This yields the same independent-normal rank
bound and dense-anchor Jacobian for the general strictly convex norm
patch without assuming nonvanishing curvature.

**Complete external-pin geometry given the flat-leaf certificates.**
Starting from the actual leaf-derivative identity on a convex domain,
Lean obtains genuine sphere patches by taking complements of the leaf
derivative kernels, uses true normal derivatives to obtain fixed
coordinate minors, and preserves their invertibility by perturbing
both base points and projected directions into a countable dense
observation family. A single global pin chart is fixed for each
coordinate choice. This proves the Hausdorff dimension bound of
ambient dimension minus k for the set of pins supplied with these
certificates, including both fixed planes and moving unit-normal
hyperplanes with a zero-dimensional parameter set.
Producing the certificates from the scalar self-similar measure
theorem, proving the paper's general absolute continuity theorem,
and completing integer sharpness remain separate.

From the repository root:

```sh
lake build ProductFibres
lake env leanchecker --fresh ProductFibres
lake env lean -t0 -DwarningAsError=true papers/product-fibres/Audit.lean
lake env lean -t0 -DwarningAsError=true papers/product-fibres/SlicingStatement.lean
lake env lean -t0 -DwarningAsError=true papers/product-fibres/FrameStatement.lean
lake env lean -t0 -DwarningAsError=true papers/product-fibres/TwoScaleStatement.lean
lake env lean -t0 -DwarningAsError=true papers/product-fibres/PartitionStatement.lean
```
