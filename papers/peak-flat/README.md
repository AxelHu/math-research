<!-- 161 geometry -->
# Fourier peaks and the flattening of convolution powers

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/PeakFlat.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Let $\theta=\limsup_{|\xi|\to\infty}|\widehat\mu(\xi)|$ for a finite-system self-similar probability whose support spans $\mathbb R^d$. For every fixed $0<q<\infty$, the $m$th root of the deficit of either $L^q$ dimension of $\mu^{*m}$ from $d$ tends to **$\theta^2$**. For $q=\infty$ it tends to **$\theta$**, without assuming symmetry. The Hausdorff and packing dimensions of the measure have the finite-order rate.

For the volume of the spectrum in the ball of radius $T$ above threshold $T^{-\delta}$, the upper and lower exponents divided by $\delta\log(1/\delta)$ both tend, as $\delta\downarrow0$, to $1/\log(1/\theta)$ (zero for Rajchman laws). This quantifies the dependence discussed after Theorem 3.10 of [Banaji and Yu](https://arxiv.org/abs/2606.09743).

The upper bounds use a signed approximation with a positive barrier. The lower bounds use a renewal chain and, for nonvanishing peaks, [Rapaport's arithmetic structure](https://arxiv.org/abs/2104.03955). No separation or irreducibility is required.

## Verification

The [proof for the original probability law](../../formal/PeakFlat/Bridge/Flattening.lean) assembles both main theorems in `PeakBridge.fourier_peak_flattening`. See the [complete statement and definitions](BridgeStatement.lean), the [component statements](Statement.lean) and [rate limits](RateStatement.lean).

The input is a probability on a nontrivial finite-dimensional real inner product space with its Borel structure. The similarities have positive weights summing to one, ratios strictly between zero and one, and a finite alphabet. The probability satisfies the self-similarity equation and its support affinely spans the ambient space. These hypotheses imply the required compact support bound. Neither centering nor a clock presentation is an input to the final theorem.

- At every fixed real order above zero, including Shannon entropy, both mesh deficits have root limit $\theta^2$. At the largest cell the limit is $\theta$. The proof includes $\theta=0$.
- Hausdorff and packing dimensions are handled for the positive-mass and full-mass conventions. Packing uses countable covers by sets with bounded dyadic upper box growth.
- The four normalized spectrum limits refer to upper and lower exponents for volume and for the unit-ball covering count. They have the same coefficient, with the zero-height branch stated separately.

The [bridge modules](../../formal/PeakFlat/Bridge/) derive separation from simultaneous stopping, obtain the discrete logarithmic scale on the reduced space and prove geometric decay of the rounding errors using Hankel determinants and finite-dimensional shifts. The translation argument uses the two possible carries per coordinate. The Lean convention uses the positive Fourier sign. The conclusions involve absolute values. The self-similar measure is specified by its probability equation. Construction of an independent address space and illustrative examples are outside the statement.

From the repository root run

~~~sh
lake build PeakFlat
lake env lean -t0 -DwarningAsError=true papers/peak-flat/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/peak-flat/RateStatement.lean
lake env lean -t0 -DwarningAsError=true papers/peak-flat/BridgeStatement.lean
lake env lean -t0 -DwarningAsError=true papers/peak-flat/Audit.lean
lake env leanchecker -v PeakFlat
lake env leanchecker --fresh -v PeakFlat
~~~

<details>
<summary>Proof components and their original local hypotheses</summary>

The following notes describe each intermediate statement before the final bridge. References below to outstanding inputs concern the individual components. The final theorem above obtains the required inputs directly.

The manuscript contains the proof. Lean checks selected components: the negative-part estimate, pointwise barrier and its iteration for a positive transfer, the complex variance identity and lagged state telescope, stability of a complex cone under successive near rank-one transfers, and the block phase and amplification estimates. The separate [rate statements](RateStatement.lean) check the final limits
from the paper's analytic bounds, including the zero-peak case: the
integer moment optimization and exact spectrum coefficient, and the
nth-root rates for both finite dimensions and the largest cell even
with the polynomial loss in the lower bound. Lean also checks the
moment-to-measure inequality on an actual measurable large-value set.
For the lower spectrum estimate,
[the packing step](../../formal/PeakFlat/Packing.lean) now proves
separation of the lacunary subset sums by their largest differing
frequency, the exact binomial count and its elementary lower bound,
and a genuine Lebesgue-volume bound on the superlevel set. A bounded
probability's characteristic function has an explicit Lipschitz bound
so each peak supplies an actual disjoint ball. The renewal analysis
providing the peak values, and the other estimates for self-similar
laws supplying the remaining hypotheses, are not end-to-end formalized.

For the finite-order entropy lower bound, the
[logarithmic barrier](../../formal/PeakFlat/EntropyBarrier.lean)
and [Fourier phases](../../formal/PeakFlat/EntropyPhase.lean)
prove the actual finite-law gain of one sixteenth of the squared
peak height per mode. [Signed lacunary separation and expansion](../../formal/PeakFlat/RieszOrthogonality.lean)
prove that a low-pass probability annihilates every nonconstant
signed mode of the test. The
[cell count](../../formal/PeakFlat/EntropyCellCounting.lean)
keeps the logarithmic oscillation and cell masses explicit, and
[the combined finite-grid entropy inequality](../../formal/PeakFlat/FourierCellEntropy.lean)
includes the exact one-sixteenth constant with the stated Fourier
and occupied-cell assumptions. [The Euclidean low-pass witness](../../formal/PeakFlat/LowPassProbability.lean)
now constructs and normalizes the square of the Fourier transform
of a real smooth compactly supported bump. Its characteristic integral
vanishes at all frequencies of norm at least one, and its measure is
bounded below by a positive multiple of volume on every prescribed
bounded ball. [Peak propagation](../../formal/PeakFlat/FrequentPeaks.lean)
derives a bounded-gap lacunary sequence from the original contracting
Fourier recursion and an extremizing sequence. [Rounding](../../formal/PeakFlat/ActualCellPhase.lean)
uses the genuine masses of the occupied cells, and
[the logarithmic entropy deficit](../../formal/PeakFlat/LogarithmicEntropyDeficit.lean)
proves the Shannon bound with loss coefficient
gamma squared divided by 16 log Q, where gamma is the actual peak
height and Q is the upper ratio of successive lacunary frequencies.
The conclusion holds for actual measurable partitions with the stated
uniform cell-volume and radius bounds. The [actual probability-law identities](../../formal/PeakFlat/ActualFourierLaw.lean)
and [convolution-power argument](../../formal/PeakFlat/ConvolutionEntropy.lean)
derive, rather than assume, the Fourier recursion and the power
identity for the paper's normalization. [The Euclidean grid](../../formal/PeakFlat/EuclideanGrid.lean)
constructs exactly the occupied half-open cells, proves they have the
correct volumes, and verifies a.e. coverage. [The Shannon dimension
deficit](../../formal/PeakFlat/ActualMeshRate.lean) now proves a lower
bound on the deficit even for the upper information dimension of
each actual convolution power: it is at least a fixed positive
constant times the extremal Fourier modulus to the power 2m.
The bound follows from the stronger eventual mesh estimate and the
definition of the extremal modulus as a limsup. [The strict Fourier
gap](../../formal/PeakFlat/FourierStrict.lean) proves, for a compact
affinely spanning self-similar law, that this limsup is strictly below
one and each nonzero frequency has modulus below one.

The [collision law](../../formal/PeakFlat/FourierCollision.lean) is
the genuine difference of two independent copies of the actual
convolution power. Its Fourier transform is precisely the corresponding
even Fourier moment. The low-pass test then bounds the [actual
Lebesgue moments and large-value spectrum](../../formal/PeakFlat/ActualMoment.lean)
from a collision small-ball estimate, with a comparison constant
independent of convolution order. The [local Fourier estimates](../../formal/PeakFlat/FourierQuadratic.lean)
prove a uniform positive difference covariance and a Gaussian modulus
bound near the origin. For genuine [finite independent
arrays](../../formal/PeakFlat/ActualArray.lean), the exact characteristic
product gives both central Gaussian and compact-annulus exponential
bounds. [Centering](../../formal/PeakFlat/CenteredLaw.lean) is performed
on the actual law, and the [cubic Taylor
estimate](../../formal/PeakFlat/CenteredTaylor.lean) yields an explicit
matching-variance Gaussian approximation error of order 1/sqrt(N)
under the normalized uniform bound.

**Signed window defect.** For a genuine finite affine mixture of
potentially different child probability measures, the Haar Jacobian
cancels the dilation of the inverse truncated characteristic transform
and produces exactly the shifted frequency cutoff. The defect vanishes
off the transition annulus. Derivative norms of an actual bounded
characteristic function are controlled by the corresponding support
radius powers. For the true finite independent array, if at least m
factors have modulus at most t throughout the annulus, the differentiated
defect preserves the t^m factor with a polynomial loss in the array size
and the cutoff scale. The Schwartz Fourier estimate turns this into
arbitrarily prescribed polynomial spatial decay; a scalar lemma shows
that a slightly larger exponential rate absorbs the polynomial loss.
The finite prefix mixture is constructed from the actual self-similar
measure identity. A uniform finite depth realizes the first crossing
in each coordinate, and the stopped scale stays in the stipulated
interval (up to the one-step minimum contraction factor). Taking the
product over the different finite prefix lists gives genuinely
independent child arrays with a common dilation and exactly the signed
transport identity above. A separate estimate shows how the lower
frequency energy and upper block bounds furnish the required positive
proportion of tested factors.

**Central positivity of the genuine signed window.** For centered,
bounded independent arrays of normalized linear maps with uniform upper
and lower block energy, the actual covariance has uniform ellipticity.
Its positive square root represents the matching anisotropic Gaussian
as a linear image of the standard Gaussian. Haar change of variables
gives the genuine inverse Fourier transform and a uniform positive
lower bound on each prescribed spatial ball. The actual array symbol
with the dilated cutoff converges in L¹ to this matching Gaussian:
the compact core uses the cubic Taylor bound, the inner tail has a
uniform Gaussian majorant, and an exponential compact-annulus bound
absorbs the polynomial support volume. This proves central positivity
without assuming the signed window is nonnegative outside the ball.
**Stopped translations and the actual probability recursion.** The
individual stopping-prefix weights sum to one by the true measure
decomposition. The centered base law forces the mean of each
stopping offset to be zero, and a geometric contraction invariant
bounds each offset on the normalized scale independently of its prefix
depth. Hoeffding's inequality on the genuine product of the discrete
prefix laws gives a uniform vector Gaussian tail. The same bound holds
for the initial arrays, and makes the probabilities of actual unit balls
dominated by a common polynomial envelope. For any probability law of
the shifts with this tail, the positive transition contracts that
envelope by a factor of 1/4 outside a fixed radius, and is bounded by a
constant multiple of the envelope globally. Separately, the genuine
array measure obeys the stopped affine recursion, giving the exact
translation and radius of the new closed ball. The uniform iteration of
this identity is verified next.

**All-scale small-ball iteration from the signed-window estimates.**
The product prefix probabilities define one positive operator. On real
parts of the signed windows it gives the dilated frequency cutoff; on
closed-ball masses it gives the actual smaller-radius recursion.
The weighted derivative bound makes the initial negative-part weight
ratio finite. For a prefix-stable class of actual arrays, the remaining
analytic estimates (central lower bound, uniform upper bound, weighted
defect, and spatial kernel bounds) imply an all-scale upper bound
whose exponent loss is linear in the defect and whose prefactor has
no inverse defect loss. Adjacent scales are explicitly controlled.
**Exact annulus block count and exponential rate.** For each list
of discarded blocks of cardinality below b, the residual sum of norms
has a strictly positive minimum on the unit sphere. Finitely many
such minima give the same cutoff for all lists, so every copy has at
least b large blocks, not only an unspecified positive fraction. For
the difference projection the adjoint blocks sum to zero, so joint
injectivity gives b at least 2. The true limsup definition controls
every sufficiently large frequency, and the product phase therefore
retains b*m factors below a stricter threshold. The differentiated
window error then has the prescribed t^(b*m) rate: the derivative and
support constants are uniform in the finite index type and the
polynomial loss is absorbed at a slightly larger rate. Composing the
first-stopped scaled-isometry factors and removing the common scale
also preserves the allowed ratio interval. The true normalized family is closed under this transition with its
choice of first-prefix depth and new linear factors. Its block-energy
upper and lower bounds hold uniformly, even though the finite index
type changes with the number of copies. The same compact-window
argument supplies both the central lower bound and a uniform absolute
upper bound, and the uniform Gaussian tails fix the spatial barrier
constants before the array and radius are chosen. Combining these
facts proves the all-scale concentration proposition for the true
normalized scaled-isometry block arrays, with exponent loss C t^(b m)
and the same prefactor for all sufficiently large m. The trivial
identity-block array is identified with the actual convolution power
by Fourier uniqueness; removing the normalization yields the
maximum-ball upper bound C r^(d - C t^m) for those convolution powers.
This is an upper bound on probabilities, not yet the matching
lower bound for the maximum-cell deficits.

**Difference arrays and the volume upper exponent.** The two signed
identity blocks `+I` and `-I` give exactly the scaled difference of two
independent convolution powers, so the genuine probability of a
difference ball has the sharper exponent loss C t^(2m). The actual
difference-ball estimate supplies the uniform even Fourier moment bound
and the large-spectrum volume estimate. Its log-volume limsup is
controlled by the corresponding power exponent; optimizing the
integer moment proves the upper leading coefficient of the volume
spectrum. The boundedness and strict-characteristic-function assumptions
are discharged for the centered compact affinely spanning similarity
inputs. Matching lower estimates using the localized extremal peaks,
and unit covers, are separate.

**Renewal deviations and the periodic phase gauge.** The actual variance
identity gives square summability on each edge and every fixed word.
Comparing two words of the same endpoint and duration gives square
summability of their phase difference when the common residual is
bounded away from zero. A uniform nearest-integer estimate transfers
this to real residuals. If the Pisot classification supplies the
bounded-denominator completed traces and exponentially small conjugate
errors, the completed traces are eventually integers, and the phases
approach a unit periodic limit at a uniform geometric rate. The
classification and construction of the completed traces are not
formalized by this result. The finite-state minorization and forced
geometric estimates apply after this gauge step. The full localization,
two-sided spectrum and maximum-cell limits are not claimed here.

**Timed renewal mixing after the gauge.** The limiting gauge is a
cocycle when simultaneous subsequential limits exist. A neutral return
word gives its exact periodicity. Dividing the original renewal
recursion by the unit gauge leaves at most the genuine phase error.
The labeled deterministic transit states reduce this lagged recursion
to a one-tick stochastic kernel and introduce no forcing error away
from the base states. Given an identified strictly positive power
and its stationary probability, the gauged Fourier ratios converge
to a common constant, with geometric bounds uniform over states.
This does not yet supply the positive power for the specific similarity
group, identify every limiting gauge and the peak height, or prove
the matching lower spectrum bounds.

**Primitivity of the discrete renewal group.** Each label has a real
positive-probability walk of precisely its duration; finite
permutations also implement inverse moves by positive repetitions.
An accessible signed unit return is replaced by two ordinary returns
of consecutive lengths, so every sufficiently large power is strictly
positive. For a generated discrete group with a unit clock element and
a finite clock kernel, the algebraic normal form explicitly supplies
both transitivity and the signed unit return. A stationary probability
is constructed from genuine finite Cesàro averages. The labeled mixing
theorem now derives these inputs instead of assuming positivity of a
Markov power and existence of stationarity. Rapaport's reduction to the
discrete group and P.V. trace classification are separate, as are the
remaining peak-height and spectrum lower bounds.

**Realizing the neutral-word and unit gauges.** A positive power of a
positive-duration label is a central pure shift in the discrete
clock group, since the finite kernel has a finite conjugation action.
Moving an exact neutral return word across a letter gives the genuine
square-summable phase lag. The completed-trace theorem now yields a
periodic phase on the entire integer clock. A single subsequence in
the countable compact product supplies simultaneous unit values at
every clock shift and state; passing the vanishing actual edge
deviations to the limit gives their cocycle identity. Geometric
mixing identifies its common constant from the selected subsequence,
and finite path products telescope to the genuine phase limit when
the original address sum converges. A positive Markov power also
gives a uniform landing probability at every late time, and the
finite averaging comparison transfers a near-extremal peak to one
specified residual component. The actual extremal subsequence and
its stopped Fourier mixture, the external Pisot trace classification,
and full lower spectrum rates are not asserted by these results.

**The actual lower volume exponent once the peak packing is available.**
Geometric centers and the exact floor-rounded threshold give a
binomial collection of separated sums. Thickening by the Lipschitz
bound produces real volumes for the original Fourier normalization
and strict threshold, and dividing its logarithm by log T yields
the stated lower exponent with only the dimension-dependent linear
loss. The leading normalized coefficient of both the liminf and
limsup is then formalized for a centered compact similarity system
*conditional on the subset-sum peak packing*. The upper collision
side is proved from the original similarity data. The transfer
operators and block sandwich estimates are proved separately as
steps toward deriving rather than assuming this packing. No
end-to-end claim for the paper or for the unit-cover and convolution
dimension conclusions is made here.

**Uniform phase-block control.** The padded gauge has exactly the
edge-phase error at late positive ticks, agrees with the unnormalized
phase at nonpositive ticks, and absorbs the finite transition interval
into one geometric constant. A positive stochastic power now also
gives a quantitative operator bound to the stationary rank-one
projection. Removing external peaks and trimming the own peak in a
padded finite block has a geometric cost independent of block length
and of how many separated peaks have been selected. Rank-one block
deviations are converted through the cone estimate into the actual
subset-sum peak lower bound whenever the Fourier values are represented
by those block transfers. The probability/address representation and
the construction of the infinite final interval remain to be supplied
for the actual localized peak argument.

**The true finite Fourier transfer limit.** The original similarity
measure equation gives an exact timed recurrence for the sum of
any fixed finite set of clock frequencies. The product of their
padded unit gauges gives precisely the product of the individual
edge phases. Since the terminal residual frequencies decay to
zero, the true Fourier modulus is the limit of the finite labeled
products on the ones vector. There is no additional independent
infinite-path-law assumption for that modulus. Consecutive window
lengths sum to the full prefix, and their product order is exact.
The last interval can be kept finite throughout: uniform rank-one
bounds pass to the same Fourier limit. The unweighted transfer is
the actual timed stochastic kernel, and the late-tail probe error
is bounded by a geometric series. The remaining application must
derive the rank-one estimates for the concrete one-peak block and
apply them across these windows; the external reduction and trace
existence are still outside this formalization.

**The actual volume coefficient from a localized Fourier clock.** The
unweighted padded transfer tends quantitatively to the actual
stationary projection. A genuine finite one-peak probe converges to
the normalized infinite-clock height after removing its last tail.
The transfer for any selected window converges uniformly to the
corresponding rank-one block, with a bound independent of the number
of chosen peaks and of the last finite horizon. Applying this to the
exact factorization into ordered windows gives geometric subset-sum
peaks, with the last interval taken to the original Fourier limit.
The localized-clock theorem applies the actual lower and upper volume
results without assuming either the subset-sum packing or the
rank-one transfer estimates. The input still includes compatible
actual clock frequencies, the normalized single-peak height, and
exponentially localized edge phases. For zero Fourier peak height,
the original centered system alone gives the volume coefficient:
no localized clock is needed. The positive-height group/trace
reduction, the unit-cover result, and the convolution dimension
conclusions are not proved by this wrapper.

**Counting unit balls.** The spectrum's minimal internal cover by
closed unit balls is finite. Its volume is bounded by that count
times the volume of one unit ball. In the other direction, small
disjoint balls around a maximal unit-separated subset lie in the
half-threshold spectrum in the radius-2T ball. Integrating the
original Fourier moment there bounds the cover count with an
additional dimension-times-threshold loss. This loss is negligible
in the paper's leading normalization. Both unit-cover exponents
therefore have the same leading coefficient as volume, with the
same localized-clock hypothesis for positive height and no clock
for zero height. This does not supply the external positive-height
reduction or the convolution-dimension theorem.

**Realizing the clock in a discrete similarity group.** The adjoint
of the represented normal form gives the exact frequency shift,
geometric radius and negative-clock decay. Recenter the actual
extremizing sequence in a fixed compact annulus to select one
nonzero limiting frequency. The original finite phased recurrence
is dominated in absolute value by its unweighted timed Markov
landing law; the genuine primitive power forces positive landing
mass into every state. This transfers the extremizing limit to
every residual clock state. For a positive periodic edge
approximation, square-summable true edge deviations construct a
unit gauge, and mixing identifies the normalized Fourier limit
(up to a single unit factor, fixed in the theorem). Negative-time
phase decay follows directly from the actual shrinking frequencies.
The combined endpoint now derives the volume and unit-cover
coefficients from the represented discrete group and the positive
periodic edge approximation. The Rapaport reduction and completed
P.V. traces needed to supply those inputs remain separate.

**The actual integer lags and trace interface.** A contracting
letter has a fixed point. Translating to that origin makes its
offset zero, and a genuine central positive power is a neutral
return word. Comparing the two placements of this word in the
actual Fourier recurrence proves square summability of the true
nearest-integer lag errors. Rationally completed traces with
geometric error then give a single uniform periodic phase
approximation for the whole finite clock. Fourier translation
preserves the peak height and normalized gauge values; on positive
clock edges it preserves the exact phase ratios, so the gauge can
be transported back to the original centered coordinates. The
volume and cover endpoints now need only the represented discrete
reduction and the arithmetic production of those completed traces.
This does not formalize Rapaport's reduction or Theorem 5.7.

**The actual order-one and order-infinity mesh dimensions.** The
occupied half-open cells have total mass one. Their volumes control
the ambient entropy bound, and the true maximum-ball estimate
controls order-infinity mesh entropy from below. Pairwise
coincidence in one cell lies in a genuine difference ball, and
the squared mass sum controls Shannon entropy via a finite
positive test. In the centered system both Shannon dimension
deficits now have the exact Fourier-peak-squared mth-root limit,
including zero peak, using the already formalized lacunary
entropy deficit. Both order-infinity deficits have upper mth-root
rate at most the Fourier peak and the exact zero-peak limit.
The positive-height order-infinity lower-rate argument, further
finite orders and the measure's Hausdorff/packing dimensions
are not claimed here.

**Every finite real Rényi order above one.** For each integer
sample count, the true independent difference vector has twice
the strong-block exponent: any nonzero dual vector has at least
two nonzero pullbacks. The paper's coincidence event for actual
occupied mesh cells lies in the corresponding finite vector ball.
Concavity compares each real order above one with Shannon and a
suitable larger integer order. The mesh dimension deficits
therefore have the exact Fourier-peak-squared mth-root limit
for every real order above one, in both mesh limits and also
when the peak height is zero. Orders below one and the
positive-height infinity endpoint are not asserted here.

**Subunit orders and Hausdorff dimension.** For every order between zero and one, the genuine cell entropy is between Shannon entropy and the logarithm of the number of occupied cells. The exact two-sample coincidence law therefore bounds the upper mth-root rate of both deficit sequences by the squared peak height; at zero peak both limits are zero. The same pair law yields a finite dyadic ball potential. Restricting an arbitrary positive-mass set to a finite-potential level set inside the support gives the ball-growth estimate required by the Hausdorff mass-distribution principle. This controls both actual Hausdorff dimensions of the probability (positive-mass and full-mass infima) and proves their roots tend to zero at zero peak. Matching lower rates at positive height, and packing dimensions, remain separate.

**Positive and negative localized tests.** A signed frequency has its true complex normalized Fourier value as a clock-transfer limit. Finite synchronized paths expand both signs of the Riesz test into signed modes, giving the exact limit against the genuine convolution power. Given explicit single-block row and tail errors for a chosen width, the Lean proof derives the respective true test-moment bounds by finite conditioning, without assuming either moment of the original measure. A negative test derives the exponentially small bad set; the low-pass witness controls the actual good-cell count, and the positive test implies the largest-cell dimension loss. These results do not yet select a width linear in the convolution order or complete the below-one and packing dimension endpoints.

**Positive localized-clock mesh rates.** With the represented clock and its normalized peak, the proof now derives geometric row errors, selects a width linear in convolution order, and proves the two missing deficit lower bounds: a constant times peak to order divided by the order for largest cells, and peak to twice the order divided by the order for positive orders below one. The composite statements then give the exact root limits upon using the separately verified upper roots. The below-one step keeps the count and mass of both good and bad cells explicitly. A generic Borel–Cantelli cover bridge is available for the Hausdorff upper bound, but does not itself supply the clock's countable cover. The reduction from arbitrary positive-peak laws to the required represented clock and completed arithmetic traces is still outside this Lean proof.

**Hausdorff and packing dimension at a localized clock.** The real good-cell covers have simultaneous power estimates for their finite counts and exceptional mass. Dyadic summation and Borel–Cantelli give a full-mass countable union of sets covered by the good cells at every sufficiently fine scale. The Hausdorff estimate uses genuine finite-diameter covers, and packing is represented as the countable stabilization of the Euclidean dyadic upper-box cover rates. Together with the separately proved Hausdorff lower bound this gives both positive-mass and full-mass roots for both dimensions. At zero peak the packing roots follow immediately from comparison. The positive measure and mesh endpoint roots are assembled in one theorem with the same explicit represented-discrete-group and completed-trace inputs as the spectrum theorem. Rapaport’s inputs producing that structure from an arbitrary positive-peak law are not formalized here.

**Orthogonal reduction and lift to the original frequency space.** A genuine positive-weight Fourier branch preserves the relative transverse error and stops at the prescribed annulus. Projecting an asymptotically tangent extremizing sequence yields exactly the original peak height; the projected law satisfies the literal projected affine IFS equation. The fixed space of a normal orthogonal subgroup is invariant. If the compact rotation group has an open identity component, its action on this space factors through a finite quotient. The discrete representation and trace inputs are now needed only in the reduced space. The quantitative clock then lifts back to the original law: the adjoint orbit, gauge, Fourier height, and local phases are all preserved by inclusion. The four spectrum coefficients and both mesh and measure endpoint rates are proved in the ambient space from this lifted clock, without claiming that the projected dimensions equal the original ones. The external structural/tangency theorem, the compact-Lie openness input, and Pisot tuple classification remain separate.

**Discrete-log and arithmetic trace assembly.** A nontrivial discrete log range supplies the positive clock step and positive letter durations. The compact rotation image on the fixed space is proved finite without an openness assumption on the original identity component: clopen approximation reduces to a small open subgroup, and elementary dyadic norm expansion forces an operator subgroup confined near the identity to be trivial. The projected clock/operator pair group is discrete and topological generation gives the signed words needed by the renewal. Separately, each supplied Pisot conjugacy block is completed to a genuine number-field trace with one denominator for every power. Omitted contracting embeddings have a geometric error; sums of blocks and all the finite clock states/letters share one rate. The remaining external inputs are Rapaport's discrete-log/tangency facts for the actual non-Rajchman system, and the spectral expansion and Pisot classification producing the algebraic blocks for actual lags.

**Actual exponential sums, with the cited inputs isolated.** Lean constructs the complexification of the genuine real orthogonal operator and splits off its complex eigenlines to expand the actual scalar orbits. The true neutral word lags are thus real exponential sums with bases of modulus the inverse clock contraction. Repeated bases are combined and zero terms removed before applying the explicit Pisot tuple classification schema. The projected-clock constructor then derives its trace input from this schema; the completed traces are not a separate hypothesis. Lean also derives the relative transverse convergence from the wedge-decay estimate and discrete log range from closedness and properness. The remaining cited external results are Rapaport’s non-Rajchman log exclusion and wedge decay, and the Pisot tuple classification itself, not the spectral or trace calculations following them.

</details>
