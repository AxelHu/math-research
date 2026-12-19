# Frames and two scales

## The dimension argument

Write $\mu=\prod_i\mu_i$. On each arm assume the finite probability
mixture $\mu_i=\sum_a p_{ia}(f_{ia})_*\mu_i$, with $p_{ia}>0$ and
$f_{ia}(x)=b_{ia}+A_{ia}x$ invertible affine. Similarities are a special case.

* [ArmLaw](../../formal/ProductFibres/ArmLaw.lean) proves the mixture
  on the full product by testing measurable rectangles. Pushing by
  one arm of one letter therefore gives a law dominated up to a constant
  by the original law. No inverse coding is involved.
* [PartDimension](../../formal/ProductFibres/PartDimension.lean) and
  [SimilarityDimension](../../formal/ProductFibres/SimilarityDimension.lean)
  use differentiation of measures in the target. The original log slopes
  use open balls. A squeeze between radii $r$ and $2r$ provides the
  closed-ball version used for differentiation. At almost every point of
  a nonzero absolutely continuous part the density is finite and positive.
  Its logarithm divided by $\log r$ tends to zero. Both exact dimensions
  are therefore equal. Similarities in the target preserve the log limit.
* [Blocks](../../formal/ProductFibres/Blocks.lean) writes arbitrary tuples
  of finite, independent words as products of one-arm generators.
  [FrameLaw](../../formal/ProductFibres/FrameLaw.lean) combines them with
  common dilations. Invariance for all projections also gives invariance
  for the inverse by substitution. Lower semicontinuity in each direction
  then handles the invertible closure in operator norm.
  The [standalone theorem](FrameStatement.lean) expands the ball limits.

## Retaining fractions of cylinders

This improves the numerical constants in the two-scale argument when the
conclusion asks for a submeasure. Use a finite stopped law
$\mu=\sum_i p_i\nu_i$. Let $\alpha\le\mu$ be the coarse restriction and
$\beta_i\le\nu_i$ the fine restrictions. Set
\[
    h=\frac{d\alpha}{d\mu},\qquad
    \alpha_i=h\,p_i\nu_i,\qquad
    w_i=\alpha_i(X),\qquad \xi=\sum_i w_i\beta_i .
\]
The density is shared across overlapping components. Its integral on each
component gives $0\le w_i\le p_i$ and $\sum_i w_i=\alpha(X)$. Thus
$\xi\le\mu$. If the two stages have losses bounded by $a,b\in[0,1]$,
then $\xi(X)\ge(1-a)(1-b)$. The total loss is at most $a+b-ab$.

Suppose $\beta_i(S)\le B$ for every $i$ and each component with
$\beta_i(S)>0$ is concentrated on $E$. Then
$w_i\beta_i(S)\le\alpha_i(E)B$ even when $\beta_i(S)=0$. Summation gives
$\xi(S)\le\alpha(E)B$. These estimates hold for **one** $\xi$ and all
admissible tests. See [Reweight](../../formal/ProductFibres/Reweight.lean).

In [TwoScale](../../formal/ProductFibres/TwoScale.lean), put
$\nu_i=(f_i)_*\mu$ and $\beta_i=(f_i)_*\tau_i$ with $\tau_i\le\mu$.
Assume $P(f_i x)=b_i+\rho Q_i x$ almost surely and the $T$-images of
each cylinder have diameter at most $\delta$ on a common full measure
set. For the joint event $S$ of $T$-radius $s$ and $P$-radius $\rho r$,
take $E$ to be the $T$-ball of radius $\delta+s$. The bound on $S$ for
$\beta_i$ follows from the bound for $\tau_i$ at $Q_i$-radius $r$ by
translation and rescaling. Coarse and fine bounds $A,B$ give the joint
bound $AB$. With $s=\rho=r=R^{-1/2}$ one recovers the two radii in
Section 3. This step uses the one-scale estimates as inputs.

The original [whole-cylinder rounding](../../formal/ProductFibres/Cylinders.lean)
remains useful if the next argument genuinely requires a subset of the
labels with unmodified probabilities. Fractional weights were only used
for the submeasure conclusion.
