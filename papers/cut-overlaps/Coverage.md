# Lean coverage for Exact overlaps with infinite past–future information

[Paper](paper.pdf) · [Source](paper.tex) · [Library](../../formal/CutOverlaps.lean) · [Declaration guide](Statement.lean) · [Axiom audit](Audit.lean)

This guide follows the two theorems in §1. It describes the proof library assembled through revision 62 and the subsequent real interval proof. **Both theorems still have steps outside Lean.** The most useful conclusions to inspect first are the following.

| Paper result | Verified conclusion | What the caller still supplies |
| --- | --- | --- |
| Theorem 1.1, real interval in a common similarity coordinate | Capped dimension from the interval, chart and source hypotheses. Includes literal signed similarities and independent letters. | Either a chart with its two bounds and conjugacy or the periodic tests below. See [the standalone check](Line.lean). |
| Theorem 1.1, general analytic maps | Exact dimension $s/\chi$ for the realized systems. The capped formula follows from the angular and return hypotheses below. | In a strict dimension deficit, a finite angular experiment and, for general maps, a conditional section estimate. For the plane, first obtain the appropriate contracting model and coordinate. |
| Theorem 1.2, similarities | $R=D\chi$ in the strict case by combining `proper_result` or `image_result` with `Similarity.equality`. | Exact dimensionality of the full image, and when $D\ge1$ the indicated exact quotient dimensions and strict inequalities. The reduction from the minimum formula to this case is on paper. |

Here $s$ is projection entropy, $D$ is the dimension of the coded measure, and $R$ is the entropy rate after merging all spellings of each product map. Entropies are in bits. Module links below point into `formal/CutOverlaps/` unless another library is specified. Names omit the initial `CutOverlaps.` where clear.

## Source law and imports

The common input is [`MobiusOverlaps.Cuts.Process`](../../formal/MobiusOverlaps/Splice.lean) on a finite nonempty alphabet with measurable singletons. It contains a stationary two-sided probability law $p$ and **the independent cut law is absolutely continuous with respect to $p$**, $p^-\otimes p^+\ll p$. The separate hypothesis [`p.Positive`](../../formal/MobiusOverlaps/Positivity.lean) means positive mass for each letter. No bound on a Radon–Nikodym derivative or finiteness of past–future information is imposed.

Three other project libraries are direct dependencies alongside Mathlib.

* [MobiusOverlaps, #262](../../formal/MobiusOverlaps.lean) is imported at the root. Its cut, information and probability lemmas supply much of §§2–3. Only the probabilistic results are needed here. No dimension formula from #262 is assumed.
* [Rows.lean](../../formal/CutOverlaps/Rows.lean) imports [`DependentOverlaps.Reveal.Cylinders`, #249](../../formal/DependentOverlaps/Reveal/Cylinders.lean). The proof of `Sections.row` uses its finite fibres with the complementary coordinates fixed. This import involves no quasi-Bernoulli assumption on the source.
* [AnalyticOverlaps, #223](../../formal/AnalyticOverlaps/FieldSystemTubes.lean) supplies the linearizing coordinate for the new periodic criterion. Its information estimates are not needed for this application.

The paper also draws on #249 for geometric and information arguments. Its citations of #252 for the multiplier classification and #254 for holomorphic comparisons are paper references. `CutOverlaps` does not import the Lean libraries for those two papers.

## §§2–3. Cuts, endpoints and a common good set

**Lemma 2.1.** In `MobiusOverlaps.Cuts.Process`, [`mutual_cut` and `reference_mutual`](../../formal/MobiusOverlaps/Mutual.lean) give equivalence at one cut and at any finite list of cuts. See also [`ergodic_power`](../../formal/MobiusOverlaps/TotalErgodicity.lean), [`blocked` and `positive_blocks`](../../formal/MobiusOverlaps/Blocking.lean), `cylinder_pos` and [`finite_energy`](../../formal/MobiusOverlaps/ConditionalPositive.lean). With letter positivity, the latter gives, almost surely, positive exterior conditional probability for every word at every finite interval.

[`many_cuts` and `transfer_events`](../../formal/MobiusOverlaps/ManyCuts.lean) allow moving deterministic cut positions with a fixed number of cuts and a common probability kernel. [`cut_information_iff`](../../formal/MobiusOverlaps/Bidirectional.lean) transfers sublinear conditional information in both directions for a finite target of at most exponential cardinality, a finite conditioning label and a measurable observation tested through finite partitions. The abstract transfer displayed in §2 with arbitrary conditioning fields has wider scope. For the actual exterior, [`Cells.outside_formula`](../../formal/CutOverlaps/ExteriorSigma.lean) uses finite readings of the exterior field and [`out`](../../formal/CutOverlaps/OutsideRate.lean) proves $I(W_n;\mathcal O_n)/n\to0$.

**Lemma 2.2.** [`two_ends`](../../formal/CutOverlaps/TwoEnds.lean) takes a uniformly absolutely continuous family of independent future laws. For fixed tolerances, `Ends` provides one cutoff and two events working for all word lengths and all experiments. The discarded-word event lies in the left event union the right event shifted to the word end. [`selected_ends`](../../formal/CutOverlaps/Selection.lean) supplies the family for boundedly many cuts followed by conditioning on events of uniformly positive probability.

**Lemma 3.1.** [`Slots.for_raw`](../../formal/CutOverlaps/RawSlots.lean) gives the version used for returns. Fix the slot length $\ell\ge1$, a strictly positive reference distribution on slot words, a section factor $0\le r<1$ and a tolerated mass loss $\epsilon>0$. One exponent $\rho>0$ works for every spacing $h=(2l+1)\ell$ with $l$ sufficiently large, using the central slot. At each such spacing one can choose a measurable path set $G$ with $p(G^c)<\epsilon$ before all horizons and tests. [`AllTests`](../../formal/CutOverlaps/Simultaneous.lean) allows the other symbols in the blocks to choose the test and the marking of at least three quarters of the slots. If the section probabilities are at most $r^s$ on every subset of $s$ marked slots, the probability on $G$ is at most $e^{-\rho a}$ for $a$ blocks. This formulation uses one large path set. The paper states eventual membership in finite-word sets $\mathcal G_a$. [`Slots.outside_blocks`](../../formal/CutOverlaps/SlotExterior.lean) also allows challenges depending on the whole exterior of the selected slots and gives the exponential bound multiplied by $p(W)$ on every exterior event $W$. See [`OutsideTests` and `Challenge`](../../formal/CutOverlaps/Horizons.lean).

## Theorem 1.1. Analytic systems

### §4.1. What follows before the overlap argument

[`rate_limit`](../../formal/CutOverlaps/Products.lean) proves the product entropy limit. [`originalLabel`](../../formal/CutOverlaps/OriginalLabels.lean) identifies spellings by equality of the actual composed maps on the chosen set $I$.

In `Components.Realized`, [`unit_intrinsic` and `real_intrinsic`](../../formal/CutOverlaps/IntervalIntrinsic.lean) construct the realization and a complex enclosure from the interval hypotheses. For $[0,1]$ these are invariance, analyticity on a neighborhood and $0<|f_i'|<1$ on the interval. [`plane_intrinsic`](../../formal/CutOverlaps/PlaneIntrinsic.lean) starts with a nonempty compact $I$ in an open set, holomorphic injections there, $f_i(I)\subset\operatorname{int}I$, strict contraction of every distinct pair in $I$ and $|f_i'|<1$ on $I$.

For every positive source, [`Intrinsic`](../../formal/CutOverlaps/PositiveDimension.lean) gives $\chi>0$, $0\le s\le R$, the entropy limit and [`Ball.Hausdorff`](../../formal/CutOverlaps/MeasureDimension.lean) at $s/\chi$. This includes exact local dimension along all positive radii tending to zero, a lower bound on every set of positive outer mass, a measurable full set attaining the dimension, and the lower and upper dimensions of the measure. Positive dimension is equivalent both to absence of a common fixed point in $I$ and to absence of atoms. No angular or return assumption enters this conclusion. See [ProjectionEntropy.lean](../../formal/CutOverlaps/ProjectionEntropy.lean) for the difference of conditional entropies, [Lyapunov.lean](../../formal/CutOverlaps/Lyapunov.lean) for the derivative evaluated at the shifted coded point, and [EntropyProfile.lean](../../formal/CutOverlaps/EntropyProfile.lean) for the uniform entropy increment estimate.

### The real interval in a common similarity coordinate

[Line.lean](Line.lean) is a separate reader check. It defines the coded point by the limit of prefix products applied to zero, takes the logarithmic derivative at the shifted point, and measures entropy using equality of **actual functions on the full interval**. It proves convergence of those prefixes for every path, measurability, a positive Lyapunov exponent, convergence of the exact product entropy rate, and the full ball and Hausdorff conclusions at $D=\min(1,R/\chi)$.

* `IntervalCheck.simultaneous` starts with the raw stationary probability, splice and letter assumptions, and the analytic maps on the unit interval as above. Supply a common bi-Lipschitz coordinate on the interval conjugating these maps to signed contracting similarities. No smoothness of the coordinate is required.
* `IntervalCheck.similarities` takes the slopes and translations, interval invariance, $0<|m_i|<1$ and the positive cut process. `IntervalCheck.independent` needs only a positive one-letter probability in place of that process. [LineBernoulli](../../formal/CutOverlaps/LineBernoulli.lean) constructs the two-sided product probability and proves shift invariance and the splice equality. The version for a common chart is `Line.independent_straight`.
* These conclusions include the case of a common fixed point. There are no angular, return, sparsity, quotient-dimension or separation hypotheses in these entries.

[LineChart](../../formal/CutOverlaps/LineChart.lean) normalizes the chart into the unit ball in one dimension. [LineProducts](../../formal/CutOverlaps/LineProducts.lean) transfers coding and bounds the original product entropy rate from above by the transformed one. [LineExponent](../../formal/CutOverlaps/LineExponent.lean) compares logarithmic clocks by secants. [LineBalls](../../formal/CutOverlaps/LineBalls.lean) transports exact dimension. [LineSimilarity](../../formal/CutOverlaps/LineSimilarity.lean) uses the similarity proof below dimension one. At dimension one the intrinsic upper bounds suffice.

[LineObstruction](../../formal/CutOverlaps/LineObstruction.lean) explains the separate branch. For literal affine maps of either sign, even with unequal ratios, a word derivative depends only on letter counts. At length $m$ its reading costs at most $|\Lambda|\log_2(m+1)$ bits under any word law and with any conditioning label. Consequently `Line.no_angles` excludes the finite angular experiment for **every** such family.

The obstruction extends to **every** common bi-Lipschitz chart, even where one cannot differentiate the chart. Write $a(P)$ for the absolute slope in this chart and $b(P,x)=\log |P'(x)|-\log a(P)$. [LineMultipliers](../../formal/CutOverlaps/LineMultipliers.lean) proves $b(P,z)=0$ at every fixed point $z$ by repeating the word. [LineRigidity](../../formal/CutOverlaps/LineRigidity.lean) proves the uniform bound
$$
 |b(P,x)-b(Q,x)|\le C|P(x)-Q(x)|
$$
at any one coded input, even for products of different lengths. [LineAngleBound](../../formal/CutOverlaps/LineAngleBound.lean) obtains the letter-count entropy bound plus a constant for each level-$L$ derivative reading given a label that, at every coded input, locates the outputs to within $2^{-L}$. This yields `Line.Chart.no_angles`. No converse about existence of an analytic change of variable is needed by this proof.

[LineStatement](../../formal/CutOverlaps/LineStatement.lean) defines `Line.Target` for general analytic maps without a common fixed point. This definition states the goal. Its general proof remains open in Lean. [LineReduction](../../formal/CutOverlaps/LineReduction.lean) proves that failure would require absence of a common chart, $0<s/\chi<1$ and $s<R$. For any chosen realization with enclosure it further requires either failure of `FiniteAngles`, or failure of `Closing` together with crowding and absence of the polynomial graph condition below. `Line.reduction` isolates the inputs still to be supplied. The implication `Line.independent_of_target` uses the general target as a hypothesis.

### An intrinsic periodic test for a common chart

Choose any letter $i$, put $g=f_i$ and let $c$ be its fixed point. Choose a letter $j$ moving $c$. For each letter $k$ use $P_k=f_k$ if $f_k(c)\ne c$, and $P_k=f_j\circ f_k$ otherwise. Every $P_k$ moves $c$. Let $x_{n,k}$ be the fixed point of $g^n P_k$.

For each $k$, ask if the numbers

$$
  \frac{|(g^n P_k)'(x_{n,k})|}{|g'(c)|^n}
$$

return to one value for an unbounded set of exponents $n$. The value and unbounded set of exponents may depend on $k$. This is a finite collection of families, each involving infinitely many lengths. Convergence alone would not suffice.

* [LinePeriodic](../../formal/CutOverlaps/LinePeriodic.lean) proves `Line.periodic_iff`. These tests are equivalent to existence of a common bi-Lipschitz coordinate as above. `Line.Chart.analytic_replacement` gives an analytic choice with nonvanishing derivative on the interval when there is no common fixed point.
* [LinePeriodNecessity](../../formal/CutOverlaps/LinePeriodNecessity.lean) gives necessity by the fixed-point identity. For sufficiency [LineLinearizer](../../formal/CutOverlaps/LineLinearizer.lean) obtains the real coordinate for $g$ from the original real analytic hypotheses, using the complex extension in this library and the Koenigs map of #223. The fixed point may be an endpoint, and $g$ may reverse orientation.
* [LinePeriodTest](../../formal/CutOverlaps/LinePeriodTest.lean) locates the accumulating fixed points and converts their multipliers to derivative data. [LineAffineTail](../../formal/CutOverlaps/LineAffineTail.lean) takes a constant sign on a subsequence, uses the analytic identity theorem, and integrates the resulting identity. [LinePeriodChart](../../formal/CutOverlaps/LinePeriodChart.lean) cancels the extra letter $j$ and recovers the strict slope bounds.
* `IntervalCheck.periodic` in [Line.lean](Line.lean) proves the same full dimension formula directly from these periodic tests, the interval and source conditions. `Line.Tests.no_angles` gives the corresponding obstruction.

### §§4–6. The capped formula and the two geometric inputs

The main conditional entries in `Components.Realized` are [`real_unit_angular` and `real_angular`](../../formal/CutOverlaps/DifferenceRealTargets.lean) and [`plane_angular` and `axis_angular`](../../formal/CutOverlaps/DifferenceComplexTargets.lean). They assume no common fixed point. The complex comparison requires a preconnected core. The axis version uses a nonempty closed invariant subset of that core lying on the real axis, with no common fixed point there. The realization is chosen before the source. The conclusions [`IntervalFormula`](../../formal/CutOverlaps/IntervalResult.lean) and [`Formula`](../../formal/CutOverlaps/DomainResult.lean) include the capped dimension, almost sure and $L^1$ convergence of normalized grid information, and the Hausdorff assertions.

Only if $s/\chi<d_0$ do these entries ask for the following two inputs, with $d_0=1$ on the interval or axis and $d_0=2$ in the plane.

1. [`Geometric.FiniteAngles`](../../formal/CutOverlaps/FiniteAngles.lean). For every $\epsilon>0$, fix a retained mass lower bound $\kappa>0$, a length factor $T$ and a cut count $k$ before all sufficiently large $L$. A `WordExperiment` uses at most $TL$ letters, the [word law](../../formal/CutOverlaps/WordScreen.lean) obtained by splitting at $k$ specified positions, a retained set of mass at least $\kappa$ and a spelling label. At every coded point the conditional entropy of the derivative reading is at least $(d_0-\epsilon)L$ under the retained law. The reading uses log modulus on the interval or axis and includes angle in the plane. `Together` compares two retained words with the same label at the **same input point** within $2^{-L}$. The paper uses a stronger image diameter bound. The library proves ingredients such as [`Continuations.derivative_stops`](../../formal/CutOverlaps/DerivativeStops.lean). The construction of the required experiments from the paper's dynamical assumptions remains external.
2. [`Realized.Closing`](../../formal/CutOverlaps/ConditionalSections.lean). Only if [`Products.Crowding`](../../formal/CutOverlaps/ProductCloud.lean) occurs must one supply $B\ge1$, $c_0>0$ and a positive slot length $\ell$ satisfying [`Components.SectionLaw`](../../formal/CutOverlaps/ReturnCounts.lean). Crowding means more than $2^{tn}$ distinct products for some fixed $t>0$ within diameter $2^{-2^{an}}$, for every fixed $a>0$ and all sufficiently large $n$ depending on $a$. `CountsAt` bounds the fraction of successful fillings by $2^{-c_0|S|}$ for every permitted guard subset $S$, fixed alternatives and outside assignment in its parameter range. The general holomorphic first-return comparison giving this count is a paper input.

There is an important special case. [GrowthReal](../../formal/CutOverlaps/GrowthReal.lean) and [GrowthPlane](../../formal/CutOverlaps/GrowthPlane.lean) give `real_unit_rational`, `plane_rational` and their interval and axis variants. [EliminationReal](../../formal/CutOverlaps/EliminationReal.lean) and [EliminationPlane](../../formal/CutOverlaps/EliminationPlane.lean) give `real_unit_algebraic`, `plane_algebraic` and the corresponding variants under a nonzero polynomial graph relation for each generator. These conditions concern the current coordinate. They remove `Closing` and retain the angular input under strict deficit. More generally see [`Geometric.HeightGrowth.equality`](../../formal/CutOverlaps/HeightExact.lean).

### Where the entropy and return estimates enter

* [`after_real_angles`](../../formal/CutOverlaps/DifferenceInterval.lean) and [`after_angles`](../../formal/CutOverlaps/DifferencePlane.lean) separate the two inputs. Under the corresponding geometric hypotheses, strict deficit and angular sampling already yield [`Components.ExpReports`](../../formal/CutOverlaps/FirstReport.lean) at cost $ns+o(n)$. [`ExpReports.precision`](../../formal/CutOverlaps/PrecisionBridge.lean) produces reports determined by the exact product, hence by the spelling, at accuracy $2^{-2^{an}}$ for every fixed real $a>0$ in Lemma 4.1. Adding `Closing` gives $R=s$.
* [`Components.TreeAt` and `TreeReports`](../../formal/CutOverlaps/TreeReports.lean) express Proposition 5.1 using one decreasing error profile tending to zero. The entropy bound uses the difference of the profile at $\lfloor 2^N/8\rfloor$ and $(2^N)^7$, so the errors can be summed. [`rate_transfer`](../../formal/CutOverlaps/RateTransfer.lean) takes these reports, `ExpReports`, experiment data and the section law as inputs. The higher-level route through [`rate_from_products`](../../formal/CutOverlaps/GeometricRate.lean) constructs the estimates from product tests and ordinary reports. It selects one good grid translation. The paper averages over an independent shift. See [`Phase.Reports.tree`](../../formal/CutOverlaps/PhaseReports.lean) for the tree estimate. Callers of the angular entries supply neither tree reports nor ordinary reports.
* For §6 see [`Slots.spelled_targets`](../../formal/CutOverlaps/FixedTargets.lean), [`Geometry.cover`](../../formal/CutOverlaps/ReturnGeometry.lean), [`Ends.report_total`](../../formal/CutOverlaps/ReportTotal.lean) and [`Ends.tested_charge`](../../formal/CutOverlaps/TestedCharge.lean). The proof charges the losses across the tree using [`maximal_weak`](../../formal/CutOverlaps/Peak.lean), a weak $(1,1)$ estimate. [`remove_exterior`](../../formal/CutOverlaps/Removal.lean) and `out` handle the exterior information.

For the planar result, the paper still passes from a general plane domain to a suitable compact contracting model, matches rates and dimensions across the geometric changes of coordinates and blocks, applies the multiplier dichotomy, and handles simultaneous affine reductions. The formal coding results on the chosen model do not perform those reductions.

## Theorem 1.2. Similarities

### §7. The verified strict case

Work in `CutOverlaps.Dictionary` with a nonempty finite coordinate set $K$, $d=|K|$, translations $c_i$, ratios $0<r_i<1$ and norm-preserving real linear maps $U_i$. The library uses `Layout.normalized`, namely $\|c_i\|+r_i\le1$ for each letter. This ensures the closed unit ball is invariant. The coded measure is `Natural.image` for the clock built from `RatioMark.maps`. Write $\mu$ for that measure. The exact-dimension hypothesis [`Ball.Exact`](../../formal/CutOverlaps/DyadicSet.lean) is the almost sure open-ball limit, with all positive radii tending to zero.

The proof can be read as three applications.

1. From the paper's zero orthogonal entropy rate `rateOf U p = 0`, [`RatioMark.rate_maps`](../../formal/CutOverlaps/PrefixMarkers.lean) gives `rateOf s p ≤ 0` for the ratio and orthogonal markers $s$. In these Lean expressions `s` denotes the marker family and `r` below denotes its clock range.
2. Given `p.Positive`, `Ball.Exact μ D` and that marker bound, [`Past.Quotient.image_result`](../../formal/CutOverlaps/QuotientFinal.lean) gives both `∃ δ > 0, SmallProjection hp r c δ` and `AbsoluteRare hp r c`. For $D\ge1$ it additionally asks for [`imageGap`](../../formal/CutOverlaps/QuotientImage.lean). For **each** nonzero common invariant subspace $V$ there must be an $E$ such that
   $$
   D<\dim V+E,\qquad \operatorname{Ball.Exact}\big((P_{V^\perp})_*\mu,E\big).
   $$
   No uniform gap over $V$ is assumed. The alternative `proper_result` takes $D<d$ and, when $D\ge1$, only the nonzero proper subspaces. [`point_quotient`](../../formal/CutOverlaps/QuotientProper.lean) handles $V$ equal to the whole space. For $D<1$, `image_result` needs no quotient data.
3. Pass `AbsoluteRare` for those same maps to [`Similarity.equality`](../../formal/CutOverlaps/AbsoluteEquality.lean) with the original zero orthogonal rate and full-image exact dimensionality. It gives
   $$
   \operatorname{rateOf}(\operatorname{Affine.letter}(\operatorname{parts}(r,U),c),p)
     =D\,\operatorname{exponent}(p,r).
   $$
   This is the product-rate equality $R=D\chi$. The lower estimate `Natural.lower_rate` in the same file uses neither the zero-rate assumption nor sparsity. [`Natural.mean_equation` and `estimate_of_exact`](../../formal/CutOverlaps/NaturalMean.lean) supply the natural-scale endpoint estimates.

### §7.1. Directions chosen from the past

The Lean argument uses projected mass estimates and short words. It reaches the estimates needed for §7.2 by a different route from the conditional-entropy proof in §7.1.

* In `Past.Quotient`, [`stable_quotient`](../../formal/CutOverlaps/QuotientStable.lean) gives control in a neighborhood of an invariant projection. [`nearby`](../../formal/CutOverlaps/QuotientImage.lean) and [`predecessors_decay` and `prefix_dominated`](../../formal/CutOverlaps/QuotientWords.lean) use actual linear maps and prefix pushforwards. The proof uses a basis from inverse word images and deletion of one coordinate at a time. [`exponential_box`](../../formal/CutOverlaps/QuotientExponent.lean) gives an exponential estimate **after** removing exceptional sets. The full intersection only needs to have mass tending to zero.
* [`low_tail` and `high_mass_bound`](../../formal/CutOverlaps/QuotientBounds.lean) give the two mass bounds. Full exact dimensionality suffices for the lower tier. The gain beyond $D-1$ uses the invariant quotient gaps transferred to the path law by `imageGap.toGap`. [`all_lengths`](../../formal/CutOverlaps/QuotientFinal.lean) uses the actual centres $f_w(0)$. First choose $\beta_1>(D-1)\chi$ and a positive lower bound on the high-tier probability. For each $0\le\beta_0<(D-1)\chi$ choose the comparison speed, then for any tolerated failure probability take all sufficiently long words. At $D=1$ the lower tier is zero. [`centred_kraft`](../../formal/CutOverlaps/QuotientKraft.lean) bounds the sum of weights in each compatible list by $3/4$.
* [`Dynamic.common_floor`](../../formal/CutOverlaps/DynamicFloor.lean) and [`Dynamic.selected_floor`](../../formal/CutOverlaps/DynamicSelected.lean) turn positive unconditional mass into a usable conditional lower bound off a common exceptional set of pasts. [`Dynamic.normal_at`](../../formal/CutOverlaps/DynamicNormals.lean) updates the direction by the inverse orthogonal prefix. Via [`Dynamic.twoPrices.projected`](../../formal/CutOverlaps/DynamicResult.lean), `image_projected` obtains [`Past.projectedTail`](../../formal/CutOverlaps/PastProjected.lean) for some $w>D-1$ when $D\ge1$. This stage needs no zero rotation rate. For each $t<w$ the probability of projected cell information below $tk$ tends to zero uniformly in the deterministic direction. The exceptional paths may depend on the direction.
* [`Past.profile`](../../formal/CutOverlaps/PastProfile.lean) works with the whole past and a measurable label taking values in `K → Fin 7`. A single integrable error with small mean works for every fixed mode, with an almost sure inequality for each mode. This is the label space used by the proof. The library makes no claim here about arbitrary conditional alphabets or a pointwise supremum over an uncountable set. [PastTerminal.lean](../../formal/CutOverlaps/PastTerminal.lean) combines the profile with full exact dimensionality and the marker bound, including the separate $D<1$ case.

### §7.2. Sparse levels, delay and the final bound

[`Frames.all_prices`](../../formal/CutOverlaps/FrameInvoice.lean) combines the two costs. [`actual_gain`](../../formal/CutOverlaps/ActualGain.lean) bounds the single-copy cost for the actual layout by $(C+\epsilon)mn$ with $C$ chosen before the span. [`SmallProjection`](../../formal/CutOverlaps/ProjectionBill.lean) controls the other cost. [`SmallProjection.absolute`](../../formal/CutOverlaps/ProjectionRare.lean) uses a positive margin and normalization to give [`AbsoluteRare`](../../formal/CutOverlaps/RareBudget.lean). For each divisibility requirement $b>0$ and $0<\eta<1$ it gives arbitrarily large $n=tb$ and then arbitrarily large $m$ with expected absolute count at most $\eta mn$ under the sampled plan. This is the quantifier order in `AbsoluteRare`. [`SmallProjection.pointwise`](../../formal/CutOverlaps/ProjectionRare.lean) proves a stronger bound. The count, still averaged over the symbols, satisfies it for all sufficiently large $n$, every positive $m$ and every fixed offset table.

[`AbsoluteRare.sparse`](../../formal/CutOverlaps/AbsoluteEndpoint.lean) constructs the sparse experiment under a putative positive rate gap. [`CutOverlaps.Lags.delay`](../../formal/CutOverlaps/LagLimit.lean) proves the delayed-observation limit for batches with positive letter durations and vanishing relative expected exceptional size. The upper-bound proof uses the quantitative estimate [`CutOverlaps.Lags.sparse`](../../formal/CutOverlaps/LagSparse.lean) in [`Affine.posterior_bound`](../../formal/CutOverlaps/FactorRate.lean). [`Similarity.from_sparse`](../../formal/CutOverlaps/SparseEndpoint.lean) rules out the rate gap.

**What remains on paper.** The general similarity proof supplies the initial rescaling, exact dimensionality for the full and quotient systems, the fibre inequality $D\le\dim V+D_V$, selection of a largest saturated subspace, passage of the hypotheses and product rates to the quotient, and lifting back to the minimum over invariant subspaces. The zero-dimensional ambient case and the automatic planar rotation condition are also outside the combined strict-case result.

## §8 and verification scope

The renewal and copying example with infinite past–future information and strict entropy loss at exact relations is on paper.

[Statement.lean](Statement.lean) displays signatures and definitions. [Audit.lean](Audit.lean) traverses all 1,187 `CutOverlaps` modules including the root and follows the axiom dependencies of their declarations. The recorded Lean 4.29.0 audit covers 11,154 declaration entries including 7,554 theorem entries, counted by module. Five generated names occur twice. The corresponding counts of distinct names are 11,149 and 7,549. The only axioms encountered were `propext`, `Classical.choice` and `Quot.sound`. The geometric inputs and dimension hypotheses above occur as explicit arguments. An axiom audit does not discharge them.
