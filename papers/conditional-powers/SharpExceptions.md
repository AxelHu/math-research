# Exact exceptional planes for the sharp products

Put $k=a+1$, $m=a+1+c+d$ and let $V$ be the $(a+c)$-dimensional
span of the cube directions. The model in
[OriginalSharpProductSource](../../formal/ConditionalPowers/OriginalSharpProductSource.lean)
uses a uniform cube in $V$ and an independent scalar law $\sigma$ along
a complementary line. Let $N\subset\mathbb R$ have Lebesgue measure
zero with $\sigma$-almost every point in $N$. Let $B$ be the resulting
product carrier and $\rho$ its product law. No compactness or dimension
assumption on $N$ is needed here.

The [pointwise dichotomy](SharpExceptionStatement.lean) holds for
**every** $k$-plane $K$. All volumes below are intrinsic to $K$.

* If $\operatorname{rank}(\pi_K|_V)<k$, then $\pi_K B$ has volume
  zero and $(\pi_K)_*\rho$ is mutually singular with volume.
* If $\pi_K|_V$ is onto, then $(\pi_K)_*\rho$ is absolutely continuous
  and $\pi_K B$ has positive volume.

Consequently, the zero-volume locus, the locus of failure of absolute
continuity and the mutual singularity locus are all equal to the
Schubert variety determined by the first condition. In the operator
metric on orthogonal projections, each has Hausdorff dimension
$k(m-k)-c$. See
[exact_locus](../../formal/ConditionalPowers/SharpExceptionEquality.lean).
This includes $c=0$, when the rank drops on every plane.

## Proof

The existing null-image estimate applies at rank loss. To obtain mutual
singularity, enlarge the null image to a measurable null set before
pushing the source. This step uses full mass in the model.

In the full-rank case the uniform cube law is absolutely continuous
with respect to Lebesgue measure on its coordinates. For a surjective
linear map, Fubini gives a translate of each target null set whose
preimage is null. Lifting the translation and using invariance on
the domain removes the translate. This proof also works when the
pushforward of the entire ambient Lebesgue measure is not locally
finite. Independent translations by the scalar contribution preserve
absolute continuity by a second Fubini argument. See
[SharpCubeDensity](../../formal/ConditionalPowers/SharpCubeDensity.lean).

The classification identifies the exceptional planes of these product
laws. Proving a prescribed source dimension, in particular at an
integer parameter for a special scalar law, is a separate question.
