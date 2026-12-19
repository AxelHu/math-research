# Sharp endpoints and one scalar direction

[SharpExactExamples](../../formal/ConditionalPowers/SharpExactExamples.lean)
proves the exact three-locus conclusion of
[SharpExceptions](SharpExceptions.md) in the paper's variables $m,k,t$.
For each $k<t\le m$ the required dimension is
$k(m-k)-(\lceil t\rceil-k)$. Every noninteger $t$ is covered by an
unconditional uniform cube and Cantor model.

## Integer parameters

For the fixed 169-map planar example let $\sigma_v$ be its projected
probability in direction $v$ and $N_v$ its projected attractor.
The [combined statement](SharpEndpointStatement.lean) takes one
direction with $|N_v|=0$ and lower local dimension at least one at
$\sigma_v$-almost every point. That same direction works for every
integer parameter in the projection theorem and every number of
arms in the star example. The hypotheses on one direction are
kept explicit in this reduction.

The upper local bound is automatic. Since Lebesgue measure is
mutually singular with $\sigma_v$, its Radon–Nikodym derivative
relative to $\sigma_v$ vanishes almost everywhere. Differentiation
on closed balls of radius $r/2$ gives $\sigma_v(B(z,r))\ge r$
for every sufficiently small $r$ at almost every $z$. The scale
can depend on $z$. This is
[SharpNullSlope](../../formal/ConditionalPowers/SharpNullSlope.lean).

The original attained invariant rank-plus-cost formula supplies the
lower bound via [from_clock](../../formal/ConditionalPowers/SharpLocalClock.lean).
An alternative sufficient input tests a single invariant subspace $V$
and cost $c$ at a point $z$ and radius $r$. With tolerance $\delta$,
the required inequalities are
$$
 c\ge-\delta,\qquad
 \frac{\log169}{\log125}\le\dim V+c+\delta,\qquad
 \operatorname{rank}(\pi_v|_V)+c\le
 \frac{\log\sigma_v(B(z,r))}{\log r}+\delta .
$$
The choices may vary with all the parameters. The rotation group of
this example forces $V$ to be zero or the entire plane, so the local
slope is at least $1-2\delta$. This calculation does not itself
establish the required probability estimates.

For tolerances tending to zero, it suffices at each tolerance to have
a sequence $r_n\to0^+$ with
$\log r_n/\log r_{n+1}\to1$ along which the outer probabilities of
failed tests are summable. The sequences may depend on the tolerance.
[SharpScalePassage](../../formal/ConditionalPowers/SharpScalePassage.lean)
uses Borel–Cantelli and a first crossing between consecutive scales.
No monotonicity or constant ratio of the radii is assumed.

## The star endpoint

The same scalar law gives a compact null set of full dimension $k$ with
a carried exact-dimensional probability. Every measurable map to
$\mathbb R^k$ that is Lipschitz on a countable cover of that set has
null image and projected law mutually singular with volume. The
[star corollary](../../formal/ConditionalPowers/SharpStarSingular.lean)
specializes this to every mixed edge choice and every tuple of pins.
