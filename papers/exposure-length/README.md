<!-- 217 combinatorics -->
# The first failure of domination and the two-form test

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/ExposureLength.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

A finite maximum of linear forms can be nonnegative on a cone even when some individual forms take negative values. Its zeros are stable if every sufficiently small admissible linear perturbation preserves them. Domination asks for every nonnegative linear form vanishing there to be bounded by a multiple of the maximum.

The least number of terms witnessing failure of domination is the minimum length of a chain of exposed faces reaching a defect in a tangent cone, plus a correction of zero or one. Once the two-term domination test passes, domination and stability agree at every finite length. Section 6 determines the pairs of first failures and their minimum dimensions.

Section 8 computes both thresholds by the same recursion on faces. For a prescribed zero cone, the exact cost separates into the cost of its minimal face, its codimension there and the number of cuts needed inside its span. Proposition 9.3 reaches a prescribed face exactly, and Corollary 9.4 gives sharp dimension bounds. Theorem 9.5 gives the sharp extra dimension cost if one can only delete original terms. The two product laws differ. A pair of smooth nonpolyhedral cones first fails domination at two terms and stability at three. Proposition 10.4 computes the exact dual distance to a new contact in any norm, and Proposition 10.5 separates pointwise and uniform bounds in the least possible dimension.

## Verification

The [TangentChains library](../../formal/TangentChains.lean) supplies the earlier support, model and section results. The present library extends its declaration namespaces with a separate module tree.

- [LengthLaw](../../formal/ExposureLength/LengthLaw.lean) and [LocalCost](../../formal/ExposureLength/LocalCost.lean) prove the exact length formula by quantifying over strict exposing chains and allow a fixed marked point with the prescribed dual cone.
- [DenseLaw](../../formal/ExposureLength/DenseLaw.lean), [TwoForms](../../formal/ExposureLength/TwoForms.lean) and [ModelTwo](../../formal/ExposureLength/ModelTwo.lean) establish the transfer to stability and to the finite-measure model tests. [QuantSupport](../../formal/ExposureLength/QuantSupport.lean) gives the quantitative supporting form.
- [SeparationCost](../../formal/ExposureLength/SeparationCost.lean), [Realize](../../formal/ExposureLength/Realize.lean), [CommonLaw](../../formal/ExposureLength/CommonLaw.lean) and [FixedPair](../../formal/ExposureLength/FixedPair.lean) prove the common recursion, the separation cost, the halfspace restriction and the transfer from contact to unbounded ratio at fixed data.

- [PairTwo](../../formal/ExposureLength/PairTwo.lean) and [PairPreserve](../../formal/ExposureLength/PairPreserve.lean) prove the factor tests and the projection step for a polyhedral factor. [PairWitness](../../formal/ExposureLength/PairWitness.lean) gives the two-term and three-term counterexamples.
- [PairNoDrift](../../formal/ExposureLength/PairNoDrift.lean) upgrades the pointwise bounds at every support to a homogeneous bound at each fixed support by finite-dimensional induction. [PairFinite](../../formal/ExposureLength/PairFinite.lean) derives a finite halfspace description by compactness. [PairLaw](../../formal/ExposureLength/PairLaw.lean) proves the product theorem at every positive integer length, including the never-failing cases.

The geometric Lean results use closed pointed cones in finite-dimensional real normed spaces. The model converses also require spanning. The manuscript treats lineality in the ambient parameter cone as well. The classification examples, the prescribed-zero-set and deletion theorems, the exact local radius formula, the four-dimensional local example and the explicit Lorentz coordinates are manuscript proofs in this version.

~~~sh
lake build ExposureLength
lake env lean -t0 -DwarningAsError=true papers/exposure-length/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/exposure-length/Audit.lean
lake env leanchecker -v ExposureLength
lake env leanchecker --fresh -v ExposureLength
~~~
