# Set projections from approximating measures

Let $S$ be a subset of an $m$-dimensional Euclidean space with
$\dim_H S=t>k\ge1$. Put $b=k(m-k)$ and $r=q+k$. The
[set statement](ProjectedSetStatement.lean) proves the projection
and slicing assertions of Theorem 1.1(2) from the approximating
models described below. It identifies $k$-planes with orthogonal
projectors in the operator-norm metric. Write $P_K$ for projection
into $K$ and $\operatorname{vol}_K$ for intrinsic volume on $K$.

There are a countable union of Schubert varieties of dimension at
most $b+k-\lceil t\rceil$ and a Borel remainder of dimension at
most $b-q$. For every plane outside their union,

$$
\operatorname{vol}_K(P_K S)>0,\qquad
\operatorname*{ess\,sup}_{y\in P_K S}
\dim_H\{x\in S:P_K x=y\}=t-k.
$$

The essential supremum uses $\operatorname{vol}_K$ restricted to
the actual image. The joint failure set has dimension at most
$b+k-\lceil t\rceil$ and admits a Borel cover with that bound.

## Inputs

Take any sequence $u_n\to t$. For every $n$ with $u_n>k$, give a
[product model](../../formal/ConditionalPowers/ProjectedSetInputs.lean)
with exact image dimension $u_n$ and maximal derivative rank $r$.
The source, coding system and countable family of rank tests may
vary with $n$. Each image law $\rho_n$ must give positive mass to
some Borel subset $T_n\subset S$. In particular, a probability
carried by a compact subset of $S$ has this property.

Each model supplies the hypotheses of the
[orthogonal measure theorem](ProjectionInputsAndExceptionalSets.md),
including the projected log-ball limits and lower semicontinuity in
the two linear target dimensions, the rank and cost conditions,
analytic zero-set nullity, and the exact local dimensions. The chart
Frostman principle is used once as a common hypothesis. Applying
the measure theorem gives $u_n\le r$, the exceptional varieties and
remainder, absolute continuity and the true conditional dimensions.
The existence of these approximating models for the manuscript's
analytic images is an input from the cited source theory. Sharpness
and the affine whole-density assertion are separate questions.

## Passage to the set

[PlaneSlices](../../formal/ConditionalPowers/PlaneSlices.lean)
uses the [intrinsic plane coarea estimate](../../formal/ConditionalPowers/OriginalPlaneCoarea.lean)
for the upper bound. The proof of that estimate transports the
coordinate estimate through an orthonormal basis of the plane.

For the lower bound fix an approximating measure $\rho$ of dimension
$u$ and a Borel set $T\subset S$ with $\rho(T)>0$. At a good plane
the nonzero law $(P_K)_*(\rho|_T)$ is absolutely continuous. Relative
to $(P_K)_*\rho$ its density is $\rho_y(T)$ for the original conditional
probabilities $\rho_y$. Thus for almost every $y$ under the restricted
law the conditional is exact dimensional of dimension $u-k$ and gives
positive mass to $T\cap P_K^{-1}(y)$. The mass distribution bound
gives a Lebesgue essential lower bound of $u-k$ for the sections of
$S$. This argument uses a positive **measurable** subset of $S$.
The [positive volume argument](PositivePlaneImages.md) alone also
works for arbitrary sets of positive outer mass.

[ProjectedSetTransfer](../../formal/ConditionalPowers/ProjectedSetTransfer.lean)
chooses witnesses with dimensions above
$\max(k,\lceil t\rceil-1,t-1/(n+1))$. Their ceilings are at least
$\lceil t\rceil$, including at integral $t$. The
[countable union argument](../../formal/ConditionalPowers/OriginalCountablePlanes.lean)
retains each entire incidence variety using its subspace and rank
threshold and keeps the Borel remainders separate. The same
exceptional set works at every selected dimension. Taking the limit
therefore gives the matching lower bound $t-k$. The
[failure-set estimate](../../formal/ConditionalPowers/SchubertReadout.lean)
uses $t\le r$ to combine the two budgets.

Finally, [restriction to the projected set](../../formal/ConditionalPowers/ProjectedSetConclusion.lean)
preserves the essential supremum because the fibre dimension vanishes
off that set. This step requires no measurability hypothesis on the
projected set or on the function of fibre dimensions.
