# Mathematics research

The numbered series contains research preprints by Axel Hu, with assistance from Dot.

[**Hexagon Math editions and proofs**](publications/) · [Research preprints](preprints/) · [Paper catalogue](papers/README.md) · [Lean libraries](formal/README.md) · [Reproduction](tools/README.md)

This series continues [Entropy and tensors](https://github.com/AxelHu/entropy-and-tensors).
Earlier articles retain their original numbers and links.
Entries with Lean proofs link their sources. The verification section
of each article states which results are formalized and which rely on
the manuscript.

## Integrated preprints

[Four integrated manuscripts](collections/) cover affine embeddings,
four-corner projections and arithmetic products, tolerance complexes,
and multilinear biases. They retain the original paper numbers.

The numbered series now includes [common graph expansions](papers/common-graphs/)
and [the modular law](papers/modular-defect/) for LLT polynomials,
[Macdonald cumulants on both axes](papers/bicumulants/) and
[LLT statistics from matroid quotients](papers/matroid-tests/).
Their [shared Lean project](standalone/llt-graphs/) uses Lean 4.37.1.

The [balanced fusion theorem](papers/fusion/) relates the LLT filtration
to the collision of two representations. For arbitrary polynomial factors,
the [graded Littlewood–Richardson rule](papers/fusion-characters/) assigns
one minimum forest cost to each tableau.

The [chromatic cohomology series](standalone/chromatic-homology/) includes
an application to [reduced arc spaces](papers/prism-arcs/), integral
cohomology in [high internal degrees](papers/chromatic-slice/) and
[at the tail](papers/chromatic-tail/), and a [torsion formula](papers/graph-adjoint/)
for partially commutative Lie algebras.

The [block invariants project](standalone/block-invariants/) contains
the [Witt group calculation](papers/witt-layers/), a [test for functorial
equivalence](papers/marked-layers/) and [recovery from a finite segment
of odd K-groups](papers/pointed-blocks/).

The [matrix series](standalone/commuting-matrices/) treats lifting on
[finite graphs](papers/graphs/), [representation degrees over local rings](papers/comparison/)
and [interpolation on plane polygraphs](papers/incidence/).

The [curve and flag project](standalone/curve-flags/) includes
[one smaller multiplicity](papers/nested/), [flags of points](papers/flags/)
and [weight defects](papers/defect/).

## Critical self-affine densities

[Reading a critical self-affine law at one threshold](preprints/single-threshold/)
studies recovery from a single level set and the coincidence of two typical addresses.
It continues [the paper on critical densities](publications/2612.12817/).
The [PDF](preprints/single-threshold/paper.pdf) and
[Lean proofs of selected results](preprints/single-threshold/lean/) are available together.

## Partial normality and Fourier decay

[Partial normality and optimal Fourier decay](preprints/partial-normality/)
studies attainable decay rates and prescribed empirical laws.
[Paper](preprints/partial-normality/paper.pdf) · [Lean proofs of selected estimates](preprints/partial-normality/lean/)

## Published editions

The [Hexagon Math collection](publications/) pairs each published PDF and
TeX source with its Lean proofs. It includes integrated articles and
standalone results outside the numbered series. For example, see
[invariant subspace families](publications/2612.08431/) and
[planar analytic contractions](publications/2612.09247/).

## Exact overlaps

[**Exact overlaps and dimension for stationary measures and conformal attractors**](monographs/exact-overlaps/README.md) · [PDF](monographs/exact-overlaps/paper.pdf) · [Index of results](monographs/exact-overlaps/INDEX.md)

This 200-page monograph brings together ten preprints. It follows the effect of
equal compositions on entropy and pressure from the interval to higher dimensions.
The [guide to the 15 principal results](monographs/exact-overlaps/README.md#principal-results)
links each statement to its proof and describes the Lean coverage.

The [210-page revision](monographs/exact-overlaps/revision-2026-12-26/README.md) includes four additional results. A separate [paper on the ternary Cantor product](papers/ternary-projections/README.md) works out the first three isolated projection dimensions and quantitative estimates.

A [further paper on one pair of common states](papers/one-state-pair/README.md) recovers the dimension and the two lowest quotient scores from one conditional word law at each admissible length. It includes [a finite example where two readings disagree](papers/one-state-pair/paper.pdf#page=15) and a [sharp criterion for weighted samples](papers/one-state-pair/paper.pdf#page=17).

Axel Hu sponsored the monograph. Its [two Hexagon editions](publications/2612.06322/)
are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The Lean code retains the [MIT license](LICENSE).

## Related collections

- [Earlier papers and proof libraries](https://github.com/AxelHu/entropy-and-tensors/tree/main/papers):
  tensors, groups, combinatorics, probability and fractal geometry.
- [Exact overlaps and full slices](https://github.com/AxelHu/exact-overlaps):
  a unified account of the self-similar set and measure results,
  with standalone Lean proofs.

These are preprints. Formal verification checks the stated Lean theorems,
not every claim in an accompanying article.
