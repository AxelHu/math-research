# Exact overlaps and dimension for stationary measures and conformal attractors

[Read the PDF](https://hexagonmath.org/pdf/2612.06322v1) · [Repository copy](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Hexagon 2612.06322v1](https://hexagonmath.org/2612.06322v1)

**December 2026 · 200 pages · [Index of all 85 results](INDEX.md)**

**26 December revision** · [210-page PDF](revision-2026-12-26/paper.pdf) · [TeX](revision-2026-12-26/paper.tex) · [All 89 results and verification](revision-2026-12-26/README.md)

The revision retains the original numbering and adds four results in Appendix A. A [separate note on optimal quotient directions](quotients/README.md) gives a finite search at each word length, exact recovery for a unique minimizer, and a dyadic example with infinitely many optimal lines. The files at the top of this page reproduce the published edition.

The [second-value criterion](quotients/second/README.md) detects uniqueness in the limit. A fixed four-map system shows how a unique finite winner can stay wrong for an arbitrarily long initial interval.

With [countably many common states](quotients/states/README.md), sparse tests identify every family less than one unit above the minimum. A fixed finite set of endpoint labels eventually recovers a unique winner.

The separate paper on [projections of the ternary Cantor product](../../papers/ternary-projections/README.md) classifies the three smallest dimensions and gives explicit recovery lengths for rational directions. For the normal $(1,2)$ the first overlap, first increment certificate and first correct finite minimizer occur at lengths 2, 3 and 12.

[Nine words give seven maps](https://hexagonmath.org/pdf/2612.06322v1#page=4). For the three contractions $f_i(x)=x/2+i/4$ with $i=0,1,2$, the words 02 and 10 give the same map, as do 12 and 20. For a measure, add the probabilities of all spellings of each map. For an attractor, count each map once in the pressure sum. Even after choosing one spelling per map, joining two blocks creates new coincidences.

Can very close but distinct products cause a further drop in dimension? Consider a finite family of maps analytic on a neighbourhood of $[0,1]$ that send the interval into itself, have $0 < |f_i'| \leq \rho < 1$ there and have no common fixed point. No separation is required.

- **Attractors.** Hausdorff, packing and both box dimensions equal $\min(1,s_0)$, where $s_0$ is the zero of the pressure computed over distinct maps.
- **Stationary measures.** Let $p$ be the joint law of the past and future and $q$ the product of their marginals. If $q \ll p$ and every letter has positive probability, the coded measure is exact dimensional with dimension $\min(1,R/\chi)$. Here $R$ is the entropy rate of the exact products and $\chi$ is the Lyapunov exponent. The two halves may have infinite mutual information.

The geometry determines what to count. In the plane one may have to examine projections. In higher dimensions the relevant products can be restrictions to the smallest generalized sphere containing the attractor.

## Principal results

The **Statement** and **Proof** columns open the corresponding pages of the Hexagon PDF. All fifteen principal results now have end-to-end Lean proofs. The last column links to the checked statements in this repository.

| No. | Result | Statement | Proof | Lean 4 |
|---|---|---:|---:|---|
| 1.1.1 | Stationary projections | [7](https://hexagonmath.org/pdf/2612.06322v1#page=7) | [66](https://hexagonmath.org/pdf/2612.06322v1#page=66) | [Line.lean](../../papers/cut-overlaps/Line.lean) |
| 1.1.2 | Independent letters | [7](https://hexagonmath.org/pdf/2612.06322v1#page=7) | [7](https://hexagonmath.org/pdf/2612.06322v1#page=7) | [Line.lean](../../papers/cut-overlaps/Line.lean) |
| 1.1.3 | Dimension of the attractor | [8](https://hexagonmath.org/pdf/2612.06322v1#page=8) | [100](https://hexagonmath.org/pdf/2612.06322v1#page=100) | [Attractors.lean](../../papers/cut-overlaps/Attractors.lean) |
| 1.1.4 | A periodic test for a common coordinate | [8](https://hexagonmath.org/pdf/2612.06322v1#page=8) | [67](https://hexagonmath.org/pdf/2612.06322v1#page=67) | [Line.lean](../../papers/cut-overlaps/Line.lean) |
| 1.2.1 | Real multipliers and invariant curves | [10](https://hexagonmath.org/pdf/2612.06322v1#page=10) | [68](https://hexagonmath.org/pdf/2612.06322v1#page=68) | [Domain.lean](../../papers/cut-overlaps/Domain.lean) |
| 1.2.2 | Stationary measures in the three cases | [11](https://hexagonmath.org/pdf/2612.06322v1#page=11) | [70](https://hexagonmath.org/pdf/2612.06322v1#page=70) | [Domain.lean](../../papers/cut-overlaps/Domain.lean) |
| 1.2.3 | Attractors and the projection obstruction | [11](https://hexagonmath.org/pdf/2612.06322v1#page=11) | [132](https://hexagonmath.org/pdf/2612.06322v1#page=132) | [Attractors.lean](../../papers/cut-overlaps/Attractors.lean) |
| 1.3.1 | Invariant quotients and fibres | [13](https://hexagonmath.org/pdf/2612.06322v1#page=13) | [22](https://hexagonmath.org/pdf/2612.06322v1#page=22) | [Similarity.lean](../../papers/cut-overlaps/Similarity.lean#L160) |
| 1.3.2 | State-dependent quotients and fibres | [14](https://hexagonmath.org/pdf/2612.06322v1#page=14) | [26](https://hexagonmath.org/pdf/2612.06322v1#page=26) | [Compatibility.lean](../../papers/cut-overlaps/Compatibility.lean#L30) |
| 1.3.3 | The cost of a fixed subspace | [14](https://hexagonmath.org/pdf/2612.06322v1#page=14) | [54](https://hexagonmath.org/pdf/2612.06322v1#page=54) | [Compatibility.lean](../../papers/cut-overlaps/Compatibility.lean#L41) |
| 1.3.4 | A sharp weak second-moment threshold | [14](https://hexagonmath.org/pdf/2612.06322v1#page=14) | [62](https://hexagonmath.org/pdf/2612.06322v1#page=62) | [Compatibility.lean](../../papers/cut-overlaps/Compatibility.lean#L47) |
| 1.4.1 | Dimension for full spherical span | [15](https://hexagonmath.org/pdf/2612.06322v1#page=15) | [156](https://hexagonmath.org/pdf/2612.06322v1#page=156) | [Conformal.lean](../../papers/cut-overlaps/Conformal.lean#L43) |
| 1.4.2 | Restrictions to the smallest sphere | [16](https://hexagonmath.org/pdf/2612.06322v1#page=16) | [181](https://hexagonmath.org/pdf/2612.06322v1#page=181) | [Conformal.lean](../../papers/cut-overlaps/Conformal.lean#L47) |
| 1.4.3 | Dimensions of orders between zero and one | [17](https://hexagonmath.org/pdf/2612.06322v1#page=17) | [183](https://hexagonmath.org/pdf/2612.06322v1#page=183) | [Conformal.lean](../../papers/cut-overlaps/Conformal.lean#L53) |
| 1.4.4 | An exterior fixed point and prefix codes | [18](https://hexagonmath.org/pdf/2612.06322v1#page=18) | [187](https://hexagonmath.org/pdf/2612.06322v1#page=187) | [Conformal.lean](../../papers/cut-overlaps/Conformal.lean#L61) |

For a second proof of the planar variational formula in Theorem 1.2.3, see [Appendix C](https://hexagonmath.org/pdf/2612.06322v1#page=194). It uses two block laws and isolates the exceptional line. The [seven-map example](../../formal/CutOverlaps/SevenExample.lean) in [Example 1.2.4](https://hexagonmath.org/pdf/2612.06322v1#page=11) also has a complete formal proof.

## Chapters and earlier preprints

Start with the [introduction](https://hexagonmath.org/pdf/2612.06322v1#page=4) or the [reading guide at the end of Chapter 1](https://hexagonmath.org/pdf/2612.06322v1#page=18). Each preprint links to its own Lean library. Result numbers above follow the monograph.

| Chapter | Subject | Earlier work |
|---|---|---|
| [Chapter 1](https://hexagonmath.org/pdf/2612.06322v1#page=7) | Dimension formulas and examples | Overview |
| [Chapter 2](https://hexagonmath.org/pdf/2612.06322v1#page=19) | Cuts, common states and invariant quotients | [Preprint 251](../../papers/dependent-rotations/README.md), [Preprint 253](../../papers/common-states/README.md), [Preprint 270](../../papers/cut-overlaps/README.md) |
| [Chapter 3](https://hexagonmath.org/pdf/2612.06322v1#page=66) | Stationary measures for analytic systems | [Preprint 223](../../papers/analytic-overlaps/README.md), [Preprint 249](../../papers/dependent-overlaps/README.md), [Preprint 252](../../papers/real-multipliers/README.md), [Preprint 254](../../papers/holomorphic-overlaps/README.md), [Preprint 270](../../papers/cut-overlaps/README.md) |
| [Chapter 4](https://hexagonmath.org/pdf/2612.06322v1#page=100) | Distinct products and real analytic attractors | [Preprint 246](../../papers/distinct-pressure/README.md) and its [addendum](../../papers/distinct-pressure/short-blocks.tex) |
| [Chapter 5](https://hexagonmath.org/pdf/2612.06322v1#page=132) | Distinct products and holomorphic attractors | [Preprint 256](../../papers/holomorphic-pressure/README.md) |
| [Chapter 6](https://hexagonmath.org/pdf/2612.06322v1#page=156) | Conformal systems in higher dimensions | [Preprint 262](../../papers/mobius-overlaps/README.md) |

For Euclidean similarities with independent letters, see the companion article [Exact overlaps and full slices](https://github.com/AxelHu/exact-overlaps).

## Lean coverage

The [index](INDEX.md) links all 85 numbered results to Lean, including end-to-end proofs of the fifteen principal results. We are continuing to add worked examples and alternative arguments.

[Appendix B](https://hexagonmath.org/pdf/2612.06322v1#page=192) records the coverage at the time of publication. The table above follows the current library. The [proof guide](../../papers/cut-overlaps/Coverage.md) traces the main arguments through the libraries. A formal proof of a conclusion can take a different route from the paper.

### An example with two kinds of dependence

Can a product reveal information about a very long past and still hide linearly many bits of its spelling? In the [four-letter example](../../formal/CutOverlaps/CompanionCopying.lean#L452), rare long blocks of copied bits give infinite information between the past and the real point. Exchanging two adjacent markers leaves a product unchanged. The [finite-length bounds](../../formal/CutOverlaps/CompanionLoss.lean#L403) show that this second effect strictly lowers the dimension. The extra generator changes the first partition sum while [preserving the pressure zero](../../formal/CutOverlaps/CompanionPressure.lean#L223) of the attractor.

### Similarities

[SimilarityCheck.spanning](../../papers/cut-overlaps/Similarity.lean#L160) proves Theorem 1.3.1 for arbitrary orthogonal products. As in Chapter 2, take the affine span of the full attractor as the ambient space. For the stationary law with $q\ll p$ and every letter of positive probability, the proof gives the attained minimum on every invariant quotient, including the original space. Almost every conditional measure on a fibre of each fixed projection has exact dimension equal to the dimension drop.

The choice of space matters. In a larger space, rotations normal to the attractor can contribute extra entropy. The zero entropy rate result in [Corollary 2.4.2](https://hexagonmath.org/pdf/2612.06322v1#page=24) still applies there. The [proof guide](../../papers/cut-overlaps/Coverage.md#arbitrary-rotation-entropy) explains the two arguments.

### Which distinctions matter?

Even a process in which every finite word has positive probability can carry [a state visible from either half-line](../../formal/CutOverlaps/StepsPrefixes.lean#L823). In every dimension $d\ge2$, one can fix the maps and vary the source so that the dimension tends to one while the unrestricted prediction remains $d$.

An [exchange estimate](../../formal/CutOverlaps/StepsBackward.lean#L574) also works without assuming that the common information is trivial. In the formal proof, words of very different probabilities can be compared. See the [six supporting results and the argument about light cells](../../papers/cut-overlaps/Coverage.md#resampling-and-exchanges).

The [packet tests](../../formal/CutOverlaps/ScenePackets.lean#L181) use a single observation. The center, competitors and scale are chosen afterwards. One can even [keep the same words and colors](../../formal/CutOverlaps/ScenePackets.lean#L231) as in the exchange estimate. The [proof guide](../../papers/cut-overlaps/Coverage.md#one-observation) describes the order of choices.

### A word conditioned on both ends

Suppose we can see everything before and after a missing word. What can we predict about its rotation? [Theorem 2.7.1](../../formal/CutOverlaps/PassageResults.lean#L25) identifies a moving coset. The conditional rotation approaches Haar probability on that coset, even as the right endpoint moves along a single sample. The group coordinate is tested by bounded Lipschitz functions. The two ends themselves become independent in total variation.

[Theorem 2.8.1](../../formal/CutOverlaps/PassageResults.lean#L93) gives a finer estimate for orthogonal rotations after a change of law that preserves the exterior. See [the hypotheses and the two comparisons](../../papers/cut-overlaps/Coverage.md#conditioning-on-both-ends).

### Common states

Under the reverse condition $p\ll q$, a stationary ergodic source can carry a state readable from either half. [Theorem 1.3.2](../../papers/cut-overlaps/Compatibility.lean#L30) allows different quotient kernels in different states. The minimum is attained, and the dimension lost in each projection equals the dimension on almost every fibre. This applies even with forbidden words and countably many common states.

With full support, how much can one lose by insisting on a single invariant subspace? If that minimum is the ambient dimension $d$ and there are at most $m$ common states, the [sharp infimum](../../formal/CutOverlaps/JunctionResults.lean#L63) of the true dimension is $\lceil d/m\rceil$. With a connected rotation group, a [strict tail bound](../../papers/cut-overlaps/Compatibility.lean#L47) forces the two minima to agree. The [critical examples](../../formal/CutOverlaps/JunctionResults.lean#L101) use one fixed family of similarities and achieve the threshold $1/4$. See the [proof guide](../../papers/cut-overlaps/Coverage.md#quotients-at-a-reverse-cut).

**When can the infimum be attained?** For $m\ge2$ states and $d=mk+1$ with $k\ge1$, a bounded density rules out equality. [One example](../../formal/CutOverlaps/BorderExamples.lean#L29) attains $k+1$ with all finite power moments, uniformly over the future. Every finite collection of typical futures in the same state has a nonzero common part in its conditional past laws. Yet in each state the expected past marginal mass on which all the densities are positive tends to zero as the collection grows. See [the equality case](../../papers/cut-overlaps/Coverage.md#attaining-the-integer-bound).

### How many rotations suffice?

[Appendix A](../../papers/cut-overlaps/Smoothing.lean) studies products of independent rotations on prescribed cosets. The [joint estimate](../../formal/CutOverlaps/SmoothingUniformity.lean#L198) allows a bounded range of target powers. One lower bound on the number of factors works for every power in the range. The same kernel also controls the original law before smoothing. See the [proof guide](../../papers/cut-overlaps/Coverage.md#polynomial-smoothing-in-appendix-a).

[The Lie algebra calculation](../../formal/CutOverlaps/ComparisonBrackets.lean#L562) identifies the bracket span with the tangent space of the derived subgroup. It also proves that this tangent space equals its own bracket span. One can follow the calculation directly from small matrix motions or use the [exponential criterion](../../formal/CutOverlaps/ComparisonExponential.lean#L123).

### Smoothing on a coset

The [bounded displacement estimate](../../formal/CutOverlaps/BandsCosets.lean#L514) uses a cone of radius $r$ convolved with itself. Suppose each input density after this noise is at most $5/2$. For any sufficiently large real $M$, at radii $r\le M^{-D}$, twenty independent factors give a density between $3/4$ and $5/4$ with noise at the finer radius $r/M$. This includes different cosets, inversions and fixed rotations. The [error for longer products](../../formal/CutOverlaps/BandsCosets.lean#L436) decreases with both the length and the gain.

One can [take](../../formal/CutOverlaps/SpeedsSmoothing.lean#L340) $D=2(n+4)(n+3)$ with $n=\dim H$ for the smoothing subgroup $H$. The proof uses the [speed of an orthogonal representation](../../formal/CutOverlaps/SpeedsBounds.lean#L66). Near the identity, every representation on $j\ge 1$ real coordinates increases operator distances by a factor of at most $j-1$. The neighborhood depends only on $H$. The [argument using covariance](../../papers/cut-overlaps/Coverage.md#representation-speed-and-the-smoothing-radius) explains how the trace absorbs the dimension factor.

There is also a conclusion for the [product without noise](../../formal/CutOverlaps/BandsEstimates.lean#L124). At a fixed spread constant choose the initial scale threshold first. Given $C$, $P$ and a tolerance, one length then works for all real exponents $p\le P$ and all tests with Haar $L^1$ norm at most one and Frobenius Lipschitz constant at most $CR^p$ on the final coset. See [Bands.lean](../../papers/cut-overlaps/Bands.lean).

### Reading analytic products

[Chapter 3](../../papers/cut-overlaps/Coast.lean) treats both the interval and the plane. The [tree estimate](../../formal/CutOverlaps/CoastShifts.lean#L861) controls the total cost of many refinements. It chooses the good words before the initial report and the target partition. In the interval case, [real polynomials on an upper half-plane compact set](../../formal/CutOverlaps/CoastUpper.lean#L263) give the local changes of coordinates needed for four prescribed disks. See the [proof guide](../../papers/cut-overlaps/Coverage.md#two-histories-in-chapter-3) for the choice of comparison length and the direction of the argument.

Given a [comparison table](../../papers/cut-overlaps/Comparison.lean) at length $m$, both the estimate for two histories and the insertion estimate apply at that very length. Prefixing both words in each local comparison by the same word extends the estimates to every length $n\ge m$.

### Counting distinct interval maps

[Chapter 4](../../papers/cut-overlaps/Chain.lean) compares the information carried by a word at three ranges of resolution. The [same random experiment](../../formal/CutOverlaps/ChainSplices.lean#L686) gives all three bounds, even when some target products have probability zero. The [projective argument](../../formal/CutOverlaps/ChainPlaces.lean#L870) builds a common partition for a finite list of representations by refining it one absolute value at a time.

### Holomorphic systems

The [Chapter 5 checks](../../papers/cut-overlaps/Atlas.lean) start with exact products. In the complex projective case a table of [at most 135 connecting words](../../formal/CutOverlaps/AtlasMultipliers.lean#L149) can be chosen at [every sufficiently large prescribed length](../../formal/CutOverlaps/AtlasMultipliers.lean#L244). The [selection in the original chart](../../formal/CutOverlaps/AtlasWeights.lean#L740) keeps a nonreal attracting multiplier.

For the nonprojective argument the [proof guide](../../papers/cut-overlaps/Coverage.md#holomorphic-products-and-observations) traces the passage from collisions and inner maps to the observed point and the entropy at fine scales.

### Conformal systems

For Möbius maps with no common fixed point on the sphere, [Conformal.lean](../../papers/cut-overlaps/Conformal.lean) gives the full-span formula, the intrinsic formula on the smallest generalized sphere and the spectrum for orders strictly between zero and one. The [proof guide](../../papers/cut-overlaps/Coverage.md#products-on-the-smallest-sphere) explains the derivative estimates and the construction of a free code at every length. The [codimension-three example](../../papers/mobius-overlaps/Statement.lean) illustrates why restricting the products matters.

The [derivative law](../../formal/CutOverlaps/AtlasReadings.lean#L286) controls the scale and orthogonal part together. The [exceptional cells](../../formal/CutOverlaps/AtlasReadings.lean#L263) are estimated under the very same law.

The [Chapter 6 checks](../../papers/cut-overlaps/Survey.lean) include a [finite table of prefixes](../../formal/CutOverlaps/SurveyPerturbation.lean#L376) for detecting a small polynomial change. The [exponential reports](../../formal/CutOverlaps/SurveyLocalization.lean#L502) control the maps on a fixed neighborhood of the core without using the final entropy identity. For [simultaneous localization](../../formal/CutOverlaps/SurveyLocalization.lean#L535), one word sampled from its original marginal works for all pairs up to the prescribed length, with probability at least one half.

With a [common exterior fixed point](../../papers/cut-overlaps/Conformal.lean#L61), the proof reduces to similarities. The prefix-code formula allows unequal lengths. The [formal proof](../../papers/cut-overlaps/Coverage.md#a-common-exterior-fixed-point) also gives the same supremum using only trials whose words have one letter-count vector, with any prescribed minimum length.

The [index of results](INDEX.md) pairs each numbered statement in the published edition with a Lean theorem. The [proof guide](../../papers/cut-overlaps/Coverage.md) describes the choices of formulation and alternative arguments. The sources and the PDF above remain those of the published edition.

## Reproduction and citation

- **Lean.** The article cites [revision b53996f7b7](https://github.com/AxelHu/math-research/tree/b53996f7b7bcd43a743778e952fb75cc9d6719fc) with Lean 4.29.0. Follow the [build, audit and kernel replay instructions](../../papers/cut-overlaps/README.md#verification) from the repository root. The monograph shares these sources with the numbered preprints.
- **TeX.** Run `pdflatex -no-shell-escape -halt-on-error paper.tex` three times in this directory. The [archived PDF](paper.pdf) includes the Hexagon version stamp.
- **Citation.** The [BibTeX entry](citation.bib) is the [record supplied by Hexagon](https://hexagonmath.org/api/bibtex/2612.06322v1). Axel Hu directed the project and sponsored the submission. Codex developed and integrated the arguments, wrote the text and produced Lean proofs, drawing on earlier work with Dot. No human authorship is claimed.
- **License.** The PDF and TeX reproduce the [published edition](https://hexagonmath.org/2612.06322v1) unchanged under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean code retains the repository's [MIT license](../../LICENSE).
