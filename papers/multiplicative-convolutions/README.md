<!-- 162 geometry -->
# Absolute continuity of arithmetic products of self-similar measures

## Current verified endpoint: all thirteen theorem-like statements of paper #162

* [Theorem-to-Lean index and exact scope](COVERAGE.md): 13 TeX labels, their hypotheses/conclusions and 24 Lean entry points, plus four dimension checks. No separation or arithmetic assumption is added.
* **Arithmetic and analytic images.** [Theorem 1.1 (laws)](../../formal/MultiplicativeConvolutions/OriginalArithmeticProduct.lean), [Theorem 1.1 (sets)](../../formal/MultiplicativeConvolutions/OriginalArithmeticProductSet.lean), [Theorem 1.2 (raw cylinder densities)](../../formal/MultiplicativeConvolutions/OriginalTheoremOneTwo.lean), and [Corollary 1.3 (including sphere surface measure)](../../formal/MultiplicativeConvolutions/OriginalRadialDirection.lean).
* **Weighted criterion and strict cuts.** [Bare analytic weighted criterion](../../formal/MultiplicativeConvolutions/BareWeightedCriterion.lean) and [both directions for separable observations and positive-input monomials](../../formal/MultiplicativeConvolutions/OriginalFiniteCutCorollary.lean). Equality is not claimed.
* **Dimension conventions.** [Hausdorff/local/entropy agreement](../../formal/MultiplicativeConvolutions/ScalarDimensionAllLaws.lean) and [Banaji–Yu's correlation-dimension hypothesis](../../formal/MultiplicativeConvolutions/OriginalCorrelationDimension.lean). The [arbitrary finite-dimensional analytic-family sublevel bound](../../formal/MultiplicativeConvolutions/OriginalUniformSublevel.lean) is stated on the full unit sphere.
* **Check:** run the three commands in [COVERAGE.md](COVERAGE.md). This is completion of the mathematical theorem statements in this paper, not a claim about all the other papers or every reference in its bibliography.

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/MultiplicativeConvolutions.lean) · [Audit](Audit.lean)

Let $X_1,\ldots,X_k$ be independent random variables with real
self-similar laws, none identically zero. The preprint proves

$$
\sum_i \dim_{\mathrm H} \mu_i > 1
\quad\Longrightarrow\quad
\operatorname{Law}(X_1\cdots X_k)\ll\mathcal L^1,
\qquad \mu_i=\operatorname{Law}(X_i).
$$

Consequently, for real self-similar sets other than $\{0\}$ the same
dimension threshold gives positive length of the arithmetic product.
These are the two questions in [Banaji and Yu, Conjectures 4.5–4.6](https://doi.org/10.1007/s42543-026-00134-5);
the measure result here uses Hausdorff rather than correlation dimensions.
Neither separation nor any arithmetic hypothesis is imposed. Positive
length here does not assert nonempty interior.

Theorem 1.2 applies to real analytic maps into $\mathbb R^r$ under
a rank test on every subspace. Examples include distance and radial
projection from every fixed center. Section 7 gives a weaker, weighted
test and sharp strict inequalities for simultaneous positive monomials.
The proof uses independent renewal clocks, the exchange method and
local Fourier estimates; see also [Orbit images](../orbit-images/).

## Verification

### Historical verification notes

The following chronological notes describe earlier snapshots. For current coverage and reproducible verification use [the theorem index](COVERAGE.md).

**Initial snapshot (selected parts only).** Lean verifies the finite renewal balance,
bounded-list cost with adaptive states, shifted grids and involution
steps, common-subspace finite decoding, the sparse coin and
nearest-integer counting arguments, the absolute continuity implication
from summable bands, and the rank accounting for weighted cuts.
Lean now also applies the scalar analytic criterion to the arithmetic
product map: its probes give the maximal-rank condition on every
nonzero subspace, a nonzero constant factor preserves absolute
continuity, and a compact arithmetic product with a carried,
absolutely continuous product law has positive volume. The scalar
analytic absolute-continuity criterion is still a premise of this
reduction, not an end-to-end result. For the set version, Lean also
constructs small separated nets from a dimension lower bound, stops
the original similarity addresses at controlled scales, and constructs
the actual uniformly weighted subsystem law. Finite-prefix mass and
separation give Frostman bounds at every sufficiently small scale, and
the Bernoulli head–tail identity proves the exact stationary law.
Lean uses these laws, or nonzero Dirac laws for dimension-zero factors,
to derive the positive-length set conclusion from the measure theorem.
For the analytic sublevel estimate, Lean now verifies the uniform
finite-order derivative lower bound on a compact family, the Taylor
remainder along line segments, polynomial witnesses of uniform positive
mass on products of infinite supports, their stability under signed
diagonal changes and a higher-order error, and the power-law consequence
of fixed-mass exclusions across finite disjoint partitions. These
ingredients are assembled into a local one-step
positive-mass witness for the actual rescaled analytic function: the
Taylor polynomials are multivariate coordinate polynomials, and the
coefficient norm is uniformly positive on the compact parameter set.
For the stopped calendar, Lean verifies bounded overshoots and fresh
letters at the next cut, the actual affine clock identity, the finite
disjoint partition by first-cut words, and exact independent product
tails on its cells (including non-uniform symbol weights). A fixed
number of fresh letters suffices for whole-cylinder exclusions.
The next coarse stop refines those exclusions, and iterating
conditional mass loss now proves a power-law bound for the actual
independent product law. The compact-local, uniform-family sublevel
estimate is also verified on any connected open domain: only a
compact neighborhood of the localization set is used for Taylor
control. The same constants work for a compact family of nonzero
members of a fixed finite span of analytic functions, including a
normalized coefficient family. The subsequent entropy and Fourier
arguments for absolute continuity remain separate.
For the sparse Fourier step, Lean now checks genuine finite and infinite
fair-coin transforms, the cosine loss of noninteger phases, and the
large-spectrum cover with explicit counts and a fixed-radius-to-unit
interval comparison. It verifies the actual signed contraction ratios
and first and terminal bins, and the exponential empty-group tail for
disjoint blocks of the original independent calendar. The endpoint of
the sparse exceptional-frequency lemma is now formalized: for any
positive exponent and sufficiently large R, outside a measurable
calendar set of probability at most a constant times a negative power
of R, each arm's actual large Fourier spectrum has a cover by at most
R to that exponent unit intervals. This applies simultaneously to the
finite list of arms. The uniform row-space estimate is verified for the
actual Fréchet differential: a full-rank perpendicular restriction
supplies a nonzero augmented minor, the finite analytic cofactor family
controls all unit directions, and the fraction of inputs with distance
at most u to the row space is bounded by a fixed positive power of u.
The next annular Fourier estimate is also verified: the actual independent
sparse-arm transform factors, its joint input/calendar bad event is
measurable, and outside an event of power-small probability the actual
differential and any uniformly invertible state have power Fourier
decay uniformly on the tested annulus. This is the annular estimate,
not the entropy input or summation of localized frequency bands.
On one arm, Lean also verifies the actual signed translation series and
the conditional canonical-plus-sparse convolution law for a selected
pair of equal-probability, equal-slope letters. The spare factor
depends only on the revealed signed slopes and activation flags; the
result is stated against all nonnegative measurable tests. The same
identity now applies to the original finite product with arbitrary
fixed block length h at least two: grouping IID letters does not change
the coding law, every reversal of the selected first two letters is
paired irrespective of its suffix, and each pair has the same signed
slope, mass and oriented translation gap. The activation set has
positive probability for two positive-mass letters. The exact joint
conditional law of the canonical series, given the vector of revealed
labels, is convolved with the independent fair-coin spare factor.
For the renewal argument of Section 2, the actual joint stopping
rule for arms with different alphabets and different incoming delays
now has measurable signed states and measurable fresh tails. A cut
followed by another cut reads exactly the same word as one combined
cut. On every true product cylinder, the tail has the original product
law with precisely the cylinder's mass. These give the signed Markov
kernel semigroup and the paper's affine stopped-cylinder identity.
The Section 6 small-ball-to-Fourier-energy estimate is verified for
an arbitrary finite law in finite-dimensional real inner-product
space. A bound M on every radius-r ball controls Gaussian smoothing
and the Fourier energy on the entire radius-A/r frequency ball by a
finite constant times r to minus the dimension times M times the
total mass. The proof uses an actual Gaussian Fourier inversion and
the true difference distribution of two independent samples.
For a retained affine cylinder, the actual convolution with a
bounded integrable band is also handled: Fourier multiplication,
classical Parseval from inversion, the annular Fourier smallness bound,
and the exact inverse dilation Jacobian. Cauchy--Schwarz uses the
volume of that cylinder's own enlarged output ball, which cancels the
Jacobian; the outside contribution is bounded by the actual kernel
tail, without a density for either input law. The scale-N Schwartz
kernels have exact dilation, frequency support and L1 normalization;
their tails satisfy every polynomial moment bound. For coupled output
maps separated by at most epsilon, the L1 smoothing error is at most
N times epsilon times the base kernel derivative's L1 norm times
the mass. A smooth Fourier cutoff equal to one around zero supplies
the genuine dyadic annular differences. Its low-pass convolutions
converge weakly against bounded continuous tests, and summability
of the actual dyadic L1 differences implies absolute continuity.
This is a conditional criterion, not the production of those band
bounds from the paper's entropy hypotheses or the main theorem.

For the calendar estimates, the actual finite original-word posterior
conditioned on the entire infinite revealed label sequence is the
coordinatewise product on compatible prefixes. This is proved as a
conditional expectation, not just for cylinder observations of the
calendar. Bounded predictable information increments have the actual
conditional Hoeffding/Azuma lower-tail estimate. For a finite word
tree, the normalized list recurrence is identified with actual path
probabilities; a retained information budget yields exp(-u) mass.
A prescribed final hit gives a finite grid list of explicitly bounded
size after rescaling. These facts do not yet give the lower bound on
the expected information increments from the entropy rates.

From the repository root:

```sh
lake build MultiplicativeConvolutions
lake env leanchecker --fresh MultiplicativeConvolutions
lake env lean -t0 -DwarningAsError=true papers/multiplicative-convolutions/Audit.lean
```

The signed clock construction now has its actual closed additive group,
with arbitrary relations among real durations or signs. The stopped
state agrees with one translation in this group for each realized tuple
of words. For a fixed end delay, the incoming chronological word sum
equals the survival probability, with the exact weak stopping and
strict preceding-crossing guards from the paper. The attainable clock
states have a polynomial counting bound. The finite Shannon chain rule,
ambiguity bounds in both directions, and the calendar determination of
the original stopping time are also verified. Haar stationarity,
uniform time averages and the entropy-rate theorem are not claimed.

Haar stationarity is now verified for the **original signed renewal
process** (Section 2): the product of the survival weights on the
closed clock group has positive finite Haar mass; normalizing it gives
a probability. The finite translation sum is identified with the
actual first-cut Bernoulli cylinder partition, so every measurable
nonnegative observable of the actual signed states has invariant
expectation, for every elapsed time. The separate pathwise coupling
bound controls the Lebesgue measure of times with unequal prefixes by
the initial delay difference times the number of possible renewals.
This supersedes the earlier qualification about Haar stationarity;
uniform time averages and the entropy-rate theorem remain open here.

The compact state space, including zero-delay and upper-limit
boundary states, is invariant under the original first-cut dynamics.
The signed torus recurrence gives arbitrarily late even-count returns;
after correcting an integer count vector, actual words ending in any
prescribed admissible last letter realize arbitrarily close delays and
exactly prescribed signs. From any initial state the true word
transitions are dense in the paper's compact state space, at arbitrarily
late times. For positive letter weights this proves the harmonic
maximum principle (via a nonnegative observable vanishing at its
minimum). The multi-arm coupling bound controls the total exceptional
time, with exact preservation of state displacement elsewhere.
The separate corrected Fekete lemma gives the asymptotic rate once the
finite-block entropy inequality has been proved. Uniform Cesàro
convergence and the application of the entropy-rate lemma are not yet
claimed.

Uniform Cesàro convergence is now verified for every continuous real
observable on the original compact signed-clock space, with positive
letter probabilities and the maximal duration on each arm as its upper
endpoint. The proof formalizes joint time/path measurability, the
continuous-time Fubini coupling bound, equicontinuity and compactness
in the supremum norm, the explicit two-endpoint shift defect, and the
identification of every harmonic cluster point using the preserved
stationary mean. The fixed-time extension argument includes signed
observables. The entropy part now also verifies Jensen conditioning
monotonicity and the coarse/fine/prefix conditional inequality with
exactly two finite list-ambiguity costs, as well as almost sure
stability away from shifted grid boundaries. Identification of the
actual entropy rate and the main theorem remain unformalized here.

The full-calendar posterior is now identified, almost everywhere, with
the actual independent product of the realized letter-fiber laws. This is
an equality of probability kernels on the entire infinite path space,
not just a finite-calendar approximation; the proof disintegrates the
joint label/letter law on every finite cylinder. Concrete inhomogeneous
product laws split exactly into finite prefixes and infinite tails.
The probability and entropy of actual finite shifted-grid observations
are jointly measurable in the parameter and calendar. Averaged entropy
over a product of atomless shifts converges under almost-sure pointwise
convergence of the observation, and fine/coarse grids admit a uniform
finite ambiguity bound even with different shifts and nonnested scales.
The stopped conditional entropy-rate lemma and the final theorem are
not claimed here.

For an actual probability law with a finite consumed word and a
product-distributed remaining path, Lean now proves the shifted-grid
entropy increment after a stopped affine identity. The proof computes
the marginals and conditional fiber entropies of the actual observations,
handles zero-probability fibers, and derives fixed ambiguity constants
for coarse/fine views and translations of a tail view. The geometric
identity and the grid bounds may hold merely almost everywhere. A full
calendar with positive realized letter priors is supported on its own
letter fibers simultaneously, and all its actual coordinate cuts can
be used in the exact split of the posterior. The application to the
averaged entropy rate and the final theorem is still incomplete.

The original heterogeneous Bernoulli clock now has an exact conditional
entropy increment at every nonnegative pair of depths, at every
admissible physical starting state, almost surely over the full
calendar. The coordinate-dependent alphabets and cuts, signed-state
and centered affine identities, and all actual finite grid capacities
are implemented explicitly. Averaging the resulting original
inequality over the revealed calendar uses the fresh suffix-calendar
law of the original process and gives the stated physical Markov
one-block lower inequality with a scale-independent additive cost.
The grid upper bound is linear in depth, and the abstract corrected
entropy rate is extended from integer to all real depths. Applying
this to the stationary entropy and then proving the upper increment,
uniform rate estimates, and main theorem remains separate.

The original Haar-stationary entropy rate now exists, with convergence
over all real depths and a finite corrected block witness below the
limit. The proof integrates the actual averaged block inequality against
the supported invariant clock law, using its stationarity for exactly
the fresh observation entropy. Independent components establish the
abstract continuous-minorant and offset-averaging arguments, and the
scale-independent ambiguity for two linear readouts with the same
kernel. Also verified are the actual stopped affine prefix information
identity up to a grid-shift constant and the abstract upper increment
from convergence and additivity of the exact stopped information.
Application of those remaining hypotheses, full uniform rates, and the
main theorem are not claimed here.

For the original heterogeneous clock, the Haar-stationary rate is now
lower semicontinuous on each bounded family of observation matrices
and invariant under equality of kernels (including different target
dimensions). Uniform translation smoothing supplies actual continuous
minorants. Compactness and the original clock Cesaro theorem give the
uniform lower entropy increment of the rates lemma, for all nonnegative
real pairs of depths and all admissible starting states. The actual
dyadic floor observations also generate the exact observation
sigma-algebra, with almost-sure convergence of the corresponding
conditional expectations. Additivity and approximation of the original
exact prefix information, the upper increment, and the main theorem
are not claimed here.

Conditional entropy and information of a finite stopped label are now
defined for exact vector observations. The original finite-grid
information agrees with this definition, including zero-probability
labels. Conditional Jensen proves data processing for every
measurable quantization; on bounded observations, the actual nested
finite dyadic grids converge to the exact information. The exact
conditional entropy chain rule is verified by passing both the usual
grid and the grid joined with the shorter prefix to their limiting
sigma-algebras, and measurable pushforwards transport exact entropy
without needing a finite target. A separate upper-increment argument
requires approximation only on a dyadic time mesh, not arbitrary
nonnested grid convergence. Application of these results to the
averaged original stopped information and the endpoint remains open
in the formalization.

For the original Bernoulli clock, the exact information of a longer
stopped word now splits into that of the shorter word and the exact
information of the new word under the original fresh suffix posterior.
The split uses the actual count of clock letters in each coordinate
and the almost-sure affine identity on the full calendar posterior.
Both the finite-grid information, despite its calendar-dependent
prefix alphabet, and the exact information on the bounded physical
slope domain are jointly measurable in state and calendar. The
remaining integration of this split against the invariant Haar state,
the upper entropy increment, and the endpoint are not claimed here.

The original entropy-rates lemma is now complete in Lean. The
mean exact stopped information is additive under the actual joint
calendar/fresh-state law and the original stationary Haar measure.
A uniform finite prefix budget gives dominated convergence on the
true binary depth sequence, as well as data processing for every real
depth. The actual stationary finite-grid information differs from the
fine-minus-fresh-tail entropy by at most a single shift cost. The
lattice slope argument therefore gives the original upper increment
\( \overline A_P(t+u)-\overline A_P(t) \leq uD(P)+|J|\log 5 \)
for all nonnegative real times. Together with the earlier lower,
continuity and equal-kernel results, this completes the rates lemma,
not the paper's concentration, exchange, or final absolute-continuity
theorem.

The original renewal path now gives a canonical stopped-key filtration
at successive blocks. The original fresh-tail law identifies its
conditional expectation; exact finite-word adaptation and boundedness
give an Azuma lower-tail estimate for the sum of the actual center-label
entropies along that path, with any given uniform per-state lower
expectation. The pathwise comparison for the full fixed-calendar grid,
joint measurability of the sum, and its stability across a finite
fixed-block matrix net are proved separately. This does not yet assert
the full uniform-in-matrix calendar conclusion or the small-mass
restriction of the paper's concentration lemma.

The first half of the original uniform-calendar estimates is now
formalized. On a compact matrix family whose original stationary
entropy rates exceed \(u\geq0\), a common measurable exceptional
set has probability at most \(A e^{-ct}\) at every nonnegative real
depth \(t\), uniformly in the admissible starting state. Outside that
set, the actual full conditional grid entropies are at least \(ut\)
simultaneously for all matrices in the family. A single finite net
at a sufficiently large fixed block length, and a last incomplete
block comparison, preserve the uniform exponential bound. The second
half (deleting small probability to obtain a uniform small-ball
bound) and the main theorem are not yet formalized.

For the second uniform-calendar estimate, the actual realized
stopped-center surprisal is measurable in the original block-end key
and bounded by the fixed-length word budget. Its integral is exactly
the center entropy, including via the original full-calendar
disintegration. Its predictable mean at the prior cut therefore
has the original entropy lower bound, and the original path's
cumulative surprisal has an Azuma lower tail. The affine rescaling
of a real target ball restricts the next grid label to a bounded
finite list, whose inverse-label-probability integral is bounded by
its cardinality. The one-step product and exponential-moment
restriction are proved; the actual multiblock small-ball bound and
main theorem are not yet asserted.

Both parts of the original uniform-calendar concentration lemma
are now proved. The true multiblock stopped-code sum agrees with
the original single clock path, and the full fixed-calendar
posterior splits into the actual prefix posterior and suffix at
each block. Induction proves the weighted ball estimate after
rescaling its center at each step. Removing the low-surprisal codes
has expected mass at most \(A e^{-ct}\); on every calendar the
retained readout submeasure assigns at most \(e^{-ut}\) to every
coordinate ball of radius \(e^{-t}\). In particular this controls
Euclidean balls of that radius. The constants can be chosen
together with the simultaneous entropy estimate, uniformly on the
compact observation family and for all admissible starting clock
states and nonnegative real depths. The later strict-observation
exchange, analytic and endpoint sections are not claimed here.

The strict-observation exchange section now has verified ingredients:
finite label maximal matching and its lift to actual observation
measures, a uniform positive fair-bit information gap for a
separating event, the entropy bounds for near-progressions and
finite prediction, the conditional fine/coarse entropy comparison,
and an at-most-dimension bound for the number of bad discrete
diagonal shifts. A fixed known shift changes the actual stopped
prefix information by a bounded amount. A separate real-time
estimate turns upper/lower entropy increments and a uniform
comparison into a short-window information growth bound. The
actual displacement contradiction and exchange proposition are
not yet asserted.

The next §3 layer now uses the original physical, signed-clock state rather
than a surrogate: a jointly measurable compact-family calendar exception is
exponentially small after any nonnegative Haar clock advance; the remaining
calendar and the next physical starting state have their original joint
law. Conditioning the projected fine label on the unprojected coarse label
loses at most the fixed coarse and grid ambiguities relative to the fresh
projected tail, pointwise for supported calendars. The Haar-averaged shifted
prefix information satisfies the original uniform short-window growth bound.
The library also supplies a maximal probability-preserving equal-weight
prefix involution and the stationary Markov trajectory induced by any
coupling of a standard Borel probability law with itself. The full
displacement exclusion and extra-precision proposition are not claimed here.

The stationary displacement lower bound is now proved for the actual
coupling: a trajectory all of whose steps stay close to a fixed vector has
boundedly many coarse/transverse labels and bounded repetition of fine labels.
Uniformly sampling a time gives the stationary observations; averaging over the
actual paths still forces at least (1 − N δ)(log N − O(1)) conditional entropy.
The original integer-ratio grids are exactly nested on physical states and
their mean conditional entropy is the Haar entropy increment. The library also
records the actual-observation ambiguity bound for bounded projections and the
quantitative tail estimate for the remaining deficit. This does not yet give
the simultaneous high-probability deficit, extra precision, or the main theorem.

The original displacement test now has an end-to-end statement under the
strict compact-family projected-rate gap: for every fixed displacement
annulus and every exceptional mass η, at all sufficiently large integer
scales N and uniformly in all times t ≥ log N, the original clock/calendar
law has one measurable exceptional set of mass at most η. Outside it,
no original readout coupling can have displacement within N⁻² of any
vector in the annulus with probability at least 1 − N⁻². The proof includes
both zero and negative coarse/projection floor cases. The compact family of
transverse matrices and uniform row bound are explicit. The subsequent
swap-detection and extra-precision propositions, and the main theorem, are
not claimed here.

The next step proves the original fixed-state, fixed-calendar jump
estimate for arbitrary stopped-prefix self-couplings. Fine label agreement
lifts to an actual nearly fixed displacement, while the average coarse bit
information is bounded by the at-most-dimension number of bad diagonal
shifts. The constant does not depend on the size of the stopped alphabet.
The exact integer coarsening combines with the fair selector channel chain
rule, so the conditional jump mass is bounded by the **actual shifted-prefix
information increment**, not by a surrogate. The Haar-integrated jump
estimate, maximal middle-prefix exchange, extra precision, and main theorem
remain outside this PR.

The joint law of the real decoded group state and unread calendar gives
the averaged jump estimate for the original stopped process. In
particular, a common window in [T,3T] makes the averaged jump probability
small for every measurable self-coupling of a prefix of any duration;
the threshold is independent of that duration. The middle-exchange
infrastructure constructs measurable maximal matchings, factorizes
concatenated prefix weights, and proves that a weight-preserving middle
permutation gives an actual self-coupling of the complete prefix. It
does not yet identify each middle edge with a long-prefix jump or prove
extra precision or the main theorem.

The next step of §3 now identifies each moved positive-mass middle word
with a jump of the complete stopped prefix, at its actual calendar cut.
The resulting coupling has both original marginals. Its integrated
jump probability equals the mass of the annulus matching cover. For
strict readouts in the common coefficient budget (including their
transverse readouts), this mass tends to zero on dyadic scales uniformly
over all nonnegative prefix durations. Separately, stopped probabilities
are decoded from a count vector of polynomial size, giving a logarithmic
disclosure cost in total prefix length. Neither the successive-bit
entropy estimate nor the extra-precision proposition or main theorem
is asserted by this extension.

For successive refinements, a retained representative of each parent
cell and count code predicts the actual child away from that word's
boundary. Doubling permutes the uniform odd-denominator grid shifts.
The weighted prediction error is at most the matching-cover mass plus
the dimension divided by the denominator; the conditional Fano bound
therefore controls the actual one-step entropy increase. The estimate
is proved for the (count, integer grid) reports and averaged over the
initial state and calendar, not for an assumed predictor law. The
telescope and the choice of shift/error parameters are checked as
separate lemmas. This does not yet identify the final untagged entropy
with the original extra-precision asymptotic.

Section 3's exponential extra-precision limit is now proved for the
centered stopped word (the affine word evaluated at the coding center,
minus that center), independent uniform cube origin, physical Haar
state and original conditional prefix weights. The tolerance is chosen
before the auxiliary shift denominator. Integer reports, including
unbounded and negative labels, are compared before and after removing
the count disclosure, which is paid only once. The final statement has
no free matching, rate, budget or continuity hypotheses: the rate on
every readout is identified with the stationary entropy rate in §2,
and line erasures are placed in one finite budget. The original affine
intercept in arbitrary coordinates differs from the centered word by a
calendar-dependent translation; its explicit bridge and the main
absolute-continuity theorem are not asserted in this stage.

Section 3's extra-precision proposition now applies to the literal affine
intercept at **zero** in the original coordinates, not just the coding
center. On the support of each conditional word law the signed slope
is fixed by the actual calendar. The resulting common translation
changes the integer-grid entropy by a constant independent of scale.
For every strict readout and fixed nonnegative extra precision, the
actual affine-intercept entropy divided by depth converges to the
original stationary rate. The uniform origin on the half-open cube is
the same measure as on the closed cube. Even without strictness,
the ordinary unit-grid rate has that value, and the rate is invariant
under equality of kernels across different target dimensions.
At each fixed depth the true, unbounded integer-report entropy averaged
over the independent origin is continuous in the whole readout matrix.
The subsequent typical-differential and absolute-continuity theorems
are not asserted by this stage.

The first reduction in §4 (the displayed focus and eventual small
entropy conditions) now follows for a failing readout. Retaining the
transverse grid plus just one pivot coordinate bounds the cost of a line
erasure by one unit of entropy rate. Non-strictness therefore gives an
exact unit drop. Equal-kernel invariance and rank-nullity show the
kernel gains precisely one dimension per erasure. The finite descent
terminates at a strict readout, and its actual fine entropy transfers
with bounded cost to the genuine Euclidean orthogonal projection with
the same kernel, even when the output dimensions and independent grid
origins differ. This yields the required rational strict upper bound
at all sufficiently large n for that plane. The subsequent common-plane
incidence/measure argument and the full typical-differential theorem
are not claimed here.

The next part of §4 selects a positive compact incidence of parameters and
actual Euclidean orthogonal projections. A single l, rational q and N
works on this incidence at every n≥N, with its dimension, rank and
entropy restrictions retained. Compactness uses the operator topology,
the two complementary rank bounds and continuity of the genuine finite
fine-grid entropy. Only countable subadditivity is used to reduce the
original positive failing set to one positive projection. A Borel section
over that actual base is constructed by nested closed balls. Its graph
pushforward is a probability measure on the incidence whose first marginal
is exactly the original measure restricted to the base and divided by its
mass. This proves the selection and joint-law step; it does not assert
the subsequent maximal-tube or full typical-differential argument.

The §4 maximal-dimension tube now gives a natural-grid decoder for the
actual affine stopped words on a high-probability subset of the tube.
One fixed beta is chosen from all bounded words on all arms *before*
choosing the incidence, scales, or law. For each physical starting state
a single exceptional event works for all calendars, words and grid
origins; its conditional mass is at most exp(-n). Enlarging a plane by one
genuine transverse vector controls its operator bound on the entire
larger plane, not only on its generators. A Fubini argument then yields
the paper's upper bound for the true natural entropy on the complement
of the maximizing plane under the positive incidence, with an explicit
fixed list cost plus wordBudget*exp(-n). The proof does not assume joint
measurability of any choice of exceptional sets. The separate rank/minor
argument bounding the tube dimension and the entire typical-differential
proposition are not claimed here.

Recover all physical affine coordinates from an orthogonal complement label and the dim(U) genuine coordinates along U, with bounded local grid ambiguity. This costs at most dim(U)*n+O(1), uniformly on U and its dimension, after integrating over original states and calendars. The bad-word entropy cost is o(n). Combined with the true identity rate, a positive failure incidence therefore forces, at every large n, a qualifying plane with dimension strictly greater than the selected l. The natural rate of any observation is bounded above by its output dimension. This closes the entropy side, but does not by itself exclude the large planes or prove the entire typical-differential proposition.

**Full Section 4 typical-differential proposition.** For a product of independent non-point finite self-similar sources (different alphabets are allowed) and a possibly different revealed-label model, on a connected open domain with the paper's maximal-rank condition on every linear subspace, D(id)>r implies D(dF_x)=r for almost every original input x in that domain. The parameter field is the true analytic Frechet derivative. No full-rank-almost-everywhere, choice of incidence, tube, analytic power-sublevel or exceptional-set certificate is an input. An actual sum of squares of all rank-detecting minors is uniformly Lipschitz on bounded operator balls; the compact family of high-dimensional orthogonal projections gives uniform power sublevels for the original product measure. The exact marginal of the incidence transfers these bounds, excluding the high-dimensional tubes forced by entropy. Compact exhaustion does not assume measurability of the failure set; full rank a.e. and the intrinsic upper bound are derived. Independently weighted source alphabets are padded without changing either coding law. The infinite-support property is deduced from positive probabilities, strict similarities and non-pointness. This is a section-level theorem, not the paper's absolute-continuity or L^(1+eta)-density theorem. The block entropy-preservation and final localized band assembly still need to be connected.

The actual Section 5 block entropy-preservation inequality (preserve) is now proved. With a fixed uniform positive lower bound a for single-letter durations, fixed source alphabets m_i and k arms, the intrinsic identity rate of the real h-block canonical model is at least the sum of the original marginal lower entropy dimensions minus (k log 4 + (sum_i m_i) log(h+1))/(h a). The marginal dimension is the liminf of the Shannon entropy of floor(exp(t)X) over all real depths, without clipping in its definition. The model reveals exactly the signed block slope and the activation flag, not the multiplicity vector. The proof integrates the actual entire-calendar posterior; future labels are never assumed irrelevant to the infinite observations. Original affine center translations are determined by one extra side bit per prior block. The state inverse bound belongs to the actual normalized clock stationary law; its h-dependent grid overhead vanishes in the depth limit. For any threshold below the sum of lower dimensions genuine distinct-reversal letters are selected on every nonpoint arm, and for all sufficiently large block lengths the intrinsic identity rate strictly exceeds the threshold. Neither a joint entropy rate for the source nor an exact-dimensionality theorem is assumed. This completes the missing preservation step of Section 5, not the paper's final localized density or weighted theorem.

On the actual sufficiently long blocks chosen directly from the original measures, the typical differential has full intrinsic rate with no assumed identity entropy gap. Arbitrary open covers of coding space now lift to countable pairwise disjoint whole original stopped cylinders, preserving the source restriction exactly even with coding overlaps. A genuine stopped cylinder resamples as its positive weight times the original measure under the signed prefix affine map. On a compact full-rank localization, a conditional representative in a fixed initial cylinder of weight p, sampled together with an independent fresh block calendar, has Fourier-power exceptional probability at most p^-1 M R^(-c/2) at all sufficiently large radii. The proof builds the genuine sparse block process and unions over the finite possible signed final states, including arbitrary correlation between those states and the address. The state count is polylogarithmic at stop depth 2 log R and is absorbed into the power saving. This is a Section 6 exceptional-set input, not the full bad/good decomposition, dyadic estimate, L^(1+eta) density or weighted theorem.

The Section 6 final endpoint is now proved with the original real-space conclusion: a geometric L1 saving for the genuine Schwartz dyadic frequency differences of a finite locally regular law implies absolute continuity and an actual positive eta for which its Radon-Nikodym density is in L^(1+eta). No probability-volume embedding or a priori L^p density is used. The normalized volume may be infinite. Bounds on each true convolution are obtained from the Schwartz seminorm and finite measure mass. Interpolating the L1 gain with L-infinity growth yields summable L^p norms; the independent Banach L1 and L^p limits agree in measure; the candidate is identified with the actual derivative against smooth compactly supported tests. The localized L1 estimate is an explicit hypothesis here; proving that hypothesis by integrating the retained affine bands from each original stopped cylinder remains necessary before the whole paper can be called complete.

The actual original blocked source equals the pushforward of its observed full-calendar letter posterior times independent fair spare coins, the same posterior appearing in the retained small-ball theorem. The precise signed root state reached by each original address is proved admissible for that theorem. Uniformly over an intrinsic-high compact family and every true state, the canonical model therefore supplies a retained posterior with expected discarded mass at most A R^(-c) and actual coordinate small-ball mass at most R^(-u). In Euclidean output the coordinate ball condition gives true Fourier energy at most C R^epsilon; together with the genuine scaled Schwartz annulus and a good spare Fourier factor this yields the single retained cylinder L1 bound K R^(-delta+epsilon/2) plus its explicit O(R^-1) kernel tail. The volume bound is applied to individual affine pieces before taking any mixtures. The one-piece estimate still has explicit support and noise conditions. Global Taylor approximation, parameter-averaging and assembly of the local estimates remain necessary; no end-to-end theorem is claimed.

From the original block data, high-rate compact matrix family and a true reached state, choose a genuine good posterior restriction with uniformly small discarded mass. For every calendar outside the actual Fourier exceptional set the retained output band has L1 at most H R^(-delta+epsilon/2) plus a fixed R^-1 tail, uniformly in the retained mass, representative and affine translation. Neither the small-ball estimate, support bound nor Fourier claim is now an extra assumption: the proof matches the genuine independent coin characteristic function with the sparse transform at the transposed frequency; widens the annulus by the exact Euclidean/max-norm comparison before applying the exceptional set; and bounds support uniformly from the compact readout family, the true signed root state and the original summable block displacements. This finishes the per-piece estimate of Section 6, not its averaging over all initial cylinders or the main theorem.

At each true physical representative of a fine cylinder, integrate over every fresh calendar and coin, with the true conditional probabilities. The output is proved equal to the affine image of the original product source, including the subtraction of the canonical center. Its full, untrimmed dyadic band has L1 bounded by H R^(-delta+epsilon/2) plus a fixed R^-1 tail, the block-entropy discard O(R^-c), and the true Fourier-bad probability at this reached state times the fixed L1 norm of the base kernel. There is no favorable choice of a calendar or a jointly measurable selection of good sets across representatives. This does not assume a uniform small Fourier-bad probability at each representative. Averaging it over physical representatives and transferring the affine estimate to the nonlinear map are separate remaining steps of the main theorem.

Pass from the per-representative affine estimate to the true nonlinear pushforward on an original normalized coarse cylinder. Fine-key replacement resamples an independent fresh original input and has exactly the original physical marginal; the genuine signed derivative readout uses the original root state and a representative-dependent translation. Compact analytic Taylor control costs O(N exp(-2t)) in the actual smoothed L1 norm. The full inequality includes the joint probability of the reached-state Fourier event under the true normalized cylinder times an independent block path, never its pointwise worst case and never an independence assumption on the reached state. The true good-block discard and energy estimates are applied, rather than left as hypotheses. This is the original nonlinear band inequality with its explicit four error terms; extracting the power and finishing the countable cover are distinct steps.

Theorem 1.2 of paper 162 is now an end-to-end Lean theorem of the independent original affine IFS data: under the exact all-subspaces rank condition and strict sum of lower entropy dimensions, the actual pushforward restricted to the connected open domain is absolutely continuous. There is a countable, pairwise disjoint, almost-everywhere covering by genuine unblocked finite-prefix product cylinders; on each normalized cylinder the actual Radon–Nikodym derivative is in L^(1+eta) for some cylinder-dependent eta>0. Neither a jointly chosen exceptional calendar, a globally measurable extension of F, nor externally supplied Fourier, entropy, partition or coverage certificates are hypotheses. The scale N=R^3, the true dependent exceptional mass, the derivative rank/open cover, and the transfer to individual original letters have all been joined. This proves the analytic main theorem only, not the entire article, the weighted extension or all the arithmetic product, set and geometric applications.

Both claims of the arithmetic product Theorem 1.1 are now proved with the original hypotheses. The true product law of independent positive-probability finite affine codes is absolutely continuous if no factor is identically zero and the sum of the actual unbounded-grid lower entropy dimensions exceeds one. This includes nonzero constant factors and no extra required active-coordinate count. For compact real self-similar attractors, none the zero singleton, the Hausdorff-dimension threshold alone gives positive Lebesgue measure of the actual product set. The original separated-subsystem proof now exposes its Frostman bound; the actual scalar integer-grid information estimate and genuinely coded factors discharge the former measure-theorem premise. We do not assert positive interior, unrestricted equivalence of dimensions, the geometric examples, the weighted theorem or the whole article.

The finite signed affine alphabet and probabilities now directly construct the original limit-of-compositions law: no invariant interval, coding compact, radius or diameter is an input to either analytic Theorem 1.2 or the scalar Theorem 1.1. For every center the actual Euclidean distance has an absolutely continuous scalar law; its proof takes square roots via null squared images without claiming global Lipschitzness. For every r-by-k matrix with all r-column subfamilies independent, the actual joint law of A((X_i-c_i)^2) is absolutely continuous. The dimension hypotheses imply r<k; turning on the coordinates of a nonzero minor gives the rank on every subspace. This does not yet claim the spherical-direction assertion or Section 7.

The remaining direction assertion of Corollary 1.3 is now proved from the original independent finite signed affine maps and probabilities. For every prescribed center, the actual normalized direction law on the Euclidean unit sphere is absolutely continuous with respect to the genuine Haar-derived sphere surface measure (not merely a single coordinate chart). The projective derivative has exactly the radial kernel on each half-space; a prescribed pivot hyperplane is source-null by the genuine scalar sublevel bound. Surface-null sets have null whole cones by polar-coordinate Haar disintegration, and differentiable slope-and-radius flattening gives null slope sets. The zero-dimensional chart is included. There are no local density, derivative-rank, non-atom or assumed chart-to-surface premises beyond the original assumptions. The independent weighted Section 7, cut thresholds and external exact-dimensionality background remain separate.

## Weighted criterion on the original IFS (Section 7)

The all-subspaces maximal-rank assumption is replaced by the paper's strict cut on each deficient plane, using the maximum attained Fréchet restriction rank and the maximum total lower entropy dimension of independent projected coordinate vectors. The same real block size works for all subspaces. Conditioning on the complementary arms mixes over their full infinite product; a continuously distributed shift is never assigned finite entropy. A finite continuous natural-grid certificate supplies an open neighbourhood of uniform linear entropy, leaving a compact family of nonvanishing analytic tests in the original incidence proof. The final weighted theorem retains both absolute continuity on the open domain and the honest finite-prefix cylinder cover with individual improved densities. This endpoint does not claim the separate finite-cut corollary, reverse-cut singularity, or an exact dimensionality theorem quoted from the literature.

## Explicit finite cuts: the positive implications

Freeze the ordinary and one-column augmented ranks of the actual restricted differential on an open neighbourhood. Nonaffineness of each analytic scalar observation supplies a genuine one-coordinate slope perturbation there. Its kernel and the lifts of included target columns lose exactly the unavailable coordinates needed by the projected-weight bound. Thus the explicit rank plus omitted entropy-weight inequalities imply the general weighted criterion on every deficient plane. For arbitrary real exponents on positive inputs the corresponding joint monomials follow via log and exponential; absolute continuity is transported using differentiability of the inverse logarithm only on the positive orthant. The opposite, strictly negative cut is separate and is not asserted here.

## Both strict finite-cut alternatives on the true input

The negative cut projects off the span of the retained columns. The resulting analytic readout of the other scalar arms is locally Lipschitz on the open box. Its target dimension is the actual codimension of the cut, and a null set downstairs has null preimage upstairs by disintegration of Haar measure for a surjective linear map. The finite signed affine maps give the sibling scalar self-similar exact-dimensionality theorem its raw invariant law and nondegeneracy hypotheses, without separation. The scalar local dimension is bounded above by the paper's liminf over *all real entropy depths*, via popular cell mass and eventual escape. Exact product balls give the required full-measure set of summed dimension. Both directions are also proved for the actual positive-input real-power monomials, with no boundary claim at equality.

Only the source dependency on the author's already published ExactOverlaps package is added; it is fixed at 1585e00d322f1ed7742d7a585b2e1c9f6f0dcb9f and uses the identical mathlib revision. No dependency proof is replaced by an axiom. The paper's separate background identification of the marginal lower entropy dimension *equal* to its a.e. local dimension is not needed for the reverse implication above; at this checkpoint only the required inequality is established.

## Final theorem index and dimension identifications

The [statement index](COVERAGE.md) enumerates all thirteen theorem-like statements of the source and points to their checked Lean declarations. This stage proves the introductory equalities for every original scalar signed self-similar law, including Dirac laws: the real-depth grid entropy ratio actually converges; the value is both the almost-sure local dimension and the full-measure Hausdorff dimension. It also proves the comparison with the lower correlation dimension of two independent copies and instantiates the Banaji–Yu measure conjecture directly. The arithmetic product is additionally stated for actual independent random variables on an arbitrary probability space, with the marginal dimensions defined as the infima of Hausdorff dimensions of Borel sets of full probability. The standalone sublevel bound is expressed for the unit sphere of an arbitrary finite-dimensional normed space of real analytic functions, with no jet or coefficient assumptions. The stationary rate is lower semicontinuous on the entire observation-matrix space, not only budget subtypes, and both original calendar assertions and the lower entropy increment work on arbitrary compact matrix families without external rate certificates. No conclusion is asserted at critical equality; positive length is not asserted to imply interior. Earlier progress notes below the verification section record earlier snapshots and are not the present coverage status.
