# Uniform sublevels by differentiation in one factor at a time

This is a second proof of the lemma labelled *analytic* in [the paper](paper.tex).
[The statement check](SublevelStatement.lean) uses the original product law
and an arbitrary finite-dimensional normed space of analytic functions.
The constant is uniform over the unit sphere. All affine hulls have been
reduced as in the paper. The condition *SIFS.Full* says that every nonempty
invariant affine subspace is the whole space.

## A small value and a large partial derivative

Fix a factor with logarithmic contractions in $[m,M]$, where $0<m\le M$.
Write $a=m/(12M)$ and $q=e^{-at}$. At generation
$n=\lfloor t/(2M)\rfloor$, every cylinder ratio $r$ satisfies
$e^{-t}\le r^2$ and $r\le q^3$ for sufficiently large $t$.

Freeze all other factors. In a fixed ball where the Taylor remainder is
bounded by $C$ times the squared distance, consider the points where
$|g|\le e^{-t}$ and the partial derivative $l$ on this factor has
$\|l\|\ge q$. In one cylinder choose an event point $x$ with a coded
preimage $z_0$. For another such point $y$ with preimage $z$, the cylinder
rotation $O$ and a bound $R$ on coded norms give

$$
 r |lO(z-z_0)| \le 2e^{-t}+C(2Rr)^2.
$$

After division by $r$, the right hand side is at most
$(2+4CR^2)q^3\le q\|lO\|/2$ for large $t$.
The affine avoidance estimate for this single full similarity system
therefore bounds the mass of the pullback by $e^{-ct}$, uniformly in
the cylinder and the witness. A pullback with no coded points has zero
mass. Stationarity gives the same bound on this factor. Integrating the
slices gives the product estimate. A fixed direction $v$ in the factor
works with the threshold $e^{-at/2}$ for $|lv|$.

Lean derives infinite affine avoidance from the finite-word theorem of
[Exact overlaps](https://github.com/AxelHu/exact-overlaps) using the
deterministic coding tail bound. The key files are
[CodedEscape](../../formal/ResonantClocks/CodedEscape.lean),
[CylinderScale](../../formal/ResonantClocks/CylinderScale.lean) and
[FibreEscape](../../formal/ResonantClocks/FibreEscape.lean).

## Descending the derivative order

For a unit parameter $p$ and a point $x$ of the compact set, some
derivative of $g_p$ is nonzero there by analytic continuation. By
multilinearity one can take its directions in individual factors.
An order-zero witness excludes small values on a neighborhood of the
pair $(p,x)$. For higher order remove the last direction $v$ and use
induction on $D_v g_p$. Its small-value event at threshold $e^{-at/2}$
is exponentially small on a neighborhood. The part where this derivative
is larger is covered by the estimate above.

For uniformity write $g_p(x)=F(x)p$ with $F$ analytic into the dual of
the parameter space. The Taylor bound for $F$ works for every unit
parameter. A finite subcover of the sphere times the compact set gives
one exponent, and $t=-\log u$ gives the required power bound. The argument
works with arbitrary overlaps, rotations and relative contraction times.

See [DirectionalJets](../../formal/ResonantClocks/DirectionalJets.lean),
[SlopeInduction](../../formal/ResonantClocks/SlopeInduction.lean) and
[AnalyticSublevel](../../formal/ResonantClocks/AnalyticSublevel.lean).
The analytic continuation lemma in *UniformAnalyticJet* is the one used
in the arithmetic products formalization.

## Consequence for analytic linear families

An analytic scalar function nonzero somewhere has null zero locus on the
open domain by compact exhaustion. Given a linear family $L_x$ and a
subspace $V$, choose a point with maximal restricted rank. Lift a basis
of the range to $V$ and project the target back to that range. The
resulting square determinant equals one at the chosen point. Wherever
it is nonzero the rank is maximal. One may intersect the resulting
full-measure sets over a countable family of subspaces, even when the
space acted on by $L_x$ differs from the parameter space.

See [RankMinor](../../formal/ResonantClocks/RankMinor.lean) and
[AlmostMaximal](../../formal/ResonantClocks/AlmostMaximal.lean).

## Nonlinear parameter families

There is a version for a compact set in joint parameter and source
space, with no assumption that the analytic functions lie in a
finite-dimensional vector space. Assume joint analyticity near every
point of the compact set. At each point, its source slice must admit
analytic continuation to a connected patch on which the slice is
nonzero somewhere. The patch may depend on the point.

[JointJets](../../formal/ResonantClocks/JointJets.lean) differentiates
in a single source factor at a time. This gives the jet induction on
each slice, with Taylor remainders bounded on a joint neighbourhood by
[JointSlope](../../formal/ResonantClocks/JointSlope.lean). A finite
cover retains a neighbourhood of the compact set. The generalized
tube lemma then gives two open neighbourhoods if the original compact
set is a product. This final strengthening allows the parameters and
the source region to move at the same time.

For example, fix a base parameter and a compact set of auxiliary
directions. It is enough to test nonvanishing for those directions
at that one parameter. The same sublevel exponent and constant work
for all nearby parameters and every original direction. The
[statement check](JointStatement.lean) uses the product of the
original self-similar measures. See also the more general
[neighbourhood theorem](../../formal/ResonantClocks/JointSublevels.lean).
