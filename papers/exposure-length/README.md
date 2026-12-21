<!-- 217 combinatorics -->
# The first failure of domination and the two-form test

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/ExposureLength.lean) · [Statements](Statement.lean) · [Audit](Audit.lean) · [Supplement](ordinary.pdf) · [Supplement source](ordinary.tex)

A finite maximum of linear forms can be nonnegative on a cone even when some individual forms take negative values. Its zeros are stable if every sufficiently small admissible linear perturbation preserves them. Domination asks for every nonnegative linear form vanishing there to be bounded by a multiple of the maximum.

The least number of terms witnessing failure of domination is the minimum length of a chain of exposed faces reaching a defect in a tangent cone, plus a correction of zero or one. Once the two-term domination test passes, domination and stability agree at every finite length. Section 6 determines the pairs of first failures and their minimum dimensions.

Section 8 computes both thresholds by the same recursion on faces. For a prescribed zero cone, the exact cost separates into the cost of its minimal face, its codimension there and the number of cuts needed inside its span. Proposition 9.3 reaches a prescribed face exactly, and Corollary 9.4 gives sharp dimension bounds. Theorem 9.5 gives the sharp extra dimension cost if one can only delete original terms. Proposition 9.6 separates the exact cost of a fixed list into its active and internal parts. Theorem 9.8 computes the sharp cost of retaining several limiting supports. In dimension five their joint cost is unbounded on one pointed cone with a fixed exposed zero ray. Theorem 9.10 gives the sharper cost if the closure of the projected cone is definable in an o-minimal expansion of the real field. For semialgebraic cones the first dimension with unbounded cost for limiting supports is six.

The [supplement on ordinary minorants](ordinary.pdf) treats prescribed nonnegative linear lower bounds without a contact condition. With an exposed zero ray fixed, the first dimensions with unbounded cost are three, four and five, according to which tests fail. When the space of bounded normals has dimension at most one, a single sublist meets the one-minorant budget for all such lower bounds at once.

The two product laws differ. A pair of smooth nonpolyhedral cones first fails domination at two terms and stability at three. Proposition 10.4 computes the exact dual distance to a new contact in any norm, and Proposition 10.5 separates pointwise and uniform bounds in the least possible dimension.

## Verification

The [TangentChains library](../../formal/TangentChains.lean) supplies the earlier support, model and section results. The present library extends its declaration namespaces with a separate module tree.

- [LengthLaw](../../formal/ExposureLength/LengthLaw.lean) and [LocalCost](../../formal/ExposureLength/LocalCost.lean) prove the exact length formula by quantifying over strict exposing chains and allow a fixed marked point with the prescribed dual cone.
- [DenseLaw](../../formal/ExposureLength/DenseLaw.lean), [TwoForms](../../formal/ExposureLength/TwoForms.lean) and [ModelTwo](../../formal/ExposureLength/ModelTwo.lean) establish the transfer to stability and to the finite-measure model tests. [QuantSupport](../../formal/ExposureLength/QuantSupport.lean) gives the quantitative supporting form.
- [SeparationCost](../../formal/ExposureLength/SeparationCost.lean), [Realize](../../formal/ExposureLength/Realize.lean), [CommonLaw](../../formal/ExposureLength/CommonLaw.lean) and [FixedPair](../../formal/ExposureLength/FixedPair.lean) prove the common recursion, the separation cost, the halfspace restriction and the transfer from contact to unbounded ratio at fixed data.
- [PairTwo](../../formal/ExposureLength/PairTwo.lean) and [PairPreserve](../../formal/ExposureLength/PairPreserve.lean) prove the factor tests and the projection step for a polyhedral factor. [PairWitness](../../formal/ExposureLength/PairWitness.lean) gives the two-term and three-term counterexamples.
- [PairNoDrift](../../formal/ExposureLength/PairNoDrift.lean) upgrades the pointwise bounds at every support to a homogeneous bound at each fixed support by finite-dimensional induction. [PairFinite](../../formal/ExposureLength/PairFinite.lean) derives a finite halfspace description by compactness. [PairLaw](../../formal/ExposureLength/PairLaw.lean) proves the product theorem at every positive integer length, including the never-failing cases.
- [PriceCount](../../formal/ExposureLength/PriceCount.lean) counts rows by pivoting. A second lost term in the same step forces a drop in the dimension of the face span. [PriceCuts](../../formal/ExposureLength/PriceCuts.lean) proves optimality of the inactive sublist against every finite system of internal inequalities.
- [PriceDelete](../../formal/ExposureLength/PriceDelete.lean), [PriceLaw](../../formal/ExposureLength/PriceLaw.lean) and [PriceFace](../../formal/ExposureLength/PriceFace.lean) give the three upper bounds of Theorem 9.5, with preservation of the whole zero cone, every unbounded ratio witness and the contacts of one chosen support. [PriceCost](../../formal/ExposureLength/PriceCost.lean) proves Proposition 9.6, including arbitrary families of signed lower bounds.

- [LimitObstruction](../../formal/ExposureLength/LimitObstruction.lean) and [LimitUnique](../../formal/ExposureLength/LimitUnique.lean) prove Lemma 9.7 and the low-codimension uniqueness statement of Theorem 9.8. [LimitLaw](../../formal/ExposureLength/LimitLaw.lean) proves the simultaneous upper bound, allowing repeated supports and positive minorants with limiting contact.
- [FloorIndependent](../../formal/ExposureLength/FloorIndependent.lean) proves independence of a minimal cover of a nonzero nonnegative minorant. [FloorFinite](../../formal/ExposureLength/FloorFinite.lean) gives a further deletion bound for an arbitrary finite family of nonnegative linear minorants, without a limiting-contact hypothesis. [FloorGreatest](../../formal/ExposureLength/FloorGreatest.lean) proves that when the space of controlled normals has dimension at most one, there is a greatest minorant on the cone. The theorem `TangentChains.Minorants.simultaneous_delete` then gives the same sublist and one-minorant budget for every minorant at once.

The geometric Lean results use closed pointed cones in finite-dimensional real normed spaces. The model converses also require spanning. The manuscript treats lineality in the ambient parameter cone as well. The classification examples, the exact cost for a prescribed zero set when new forms are allowed, the sharpness examples for deletion and simultaneous supports, the minimum ambient dimension in Corollary 9.9, the definable-cone refinement in Theorem 9.10, the extremizers and dimension thresholds for ordinary minorants, the exact local radius formula, the four-dimensional local example and the explicit Lorentz coordinates are manuscript proofs in this version.

~~~sh
lake build ExposureLength
lake env lean -t0 -DwarningAsError=true papers/exposure-length/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/exposure-length/Audit.lean
lake env leanchecker -v ExposureLength
lake env leanchecker --fresh -v ExposureLength
~~~
