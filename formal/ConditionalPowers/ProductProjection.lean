import ConditionalPowers.OriginalGrassmannProductLaw
import ConditionalPowers.OriginalApproximantProductLaw
import ConditionalPowers.OriginalAddressSpan
import ConditionalPowers.ProjectionLawFromInputs

/-! The two source readouts with the ordinary and augmented
projection estimates supplied by the same product model. -/

noncomputable section
set_option maxHeartbeats 2200000
open MeasureTheory Set Metric Real
open scoped ENNReal
namespace ConditionalPowers.ProductProjection
open OrdinaryStop TransferStops BernoulliPrepend RealStopGeometry
  FirstGoodCylinders QuantifiedCylinders FibreMeasure PhysicalJointRows
  OriginalGrassmannMeasure ProjectionExceptionalSet

variable {I : Type*} [Fintype I] [DecidableEq I] {Letters : I → Type*}
  [∀ i, Fintype (Letters i)] [∀ i, MeasurableSpace (Letters i)]
  [∀ i, MeasurableSingletonClass (Letters i)]
  [∀ i, TopologicalSpace (Letters i)] [∀ i, DiscreteTopology (Letters i)]
  [∀ i, BorelSpace (Letters i)] [∀ i, Nonempty (Letters i)]
  {T : I → Type*} [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)]
  [∀ i, FiniteDimensional ℝ (T i)] [∀ i, MeasurableSpace (T i)]
  [∀ i, BorelSpace (T i)] [∀ i, SecondCountableTopology (T i)]
  [StandardBorelSpace (∀ i, T i)] [HasBesicovitchCovering (∀ i, T i)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
  [HasBesicovitchCovering Z] [StandardBorelSpace Z]

/-- Positive Bernoulli weights and the true affine span of each factor.
The full law and the approximant used for slicing share the same
dimension functions, frame actions, grid bounds and chart hypotheses.
Neither analytical nullity nor a Frostman principle is an input. -/
theorem measure_and_approximant {ι : Type*} [Countable ι] {m k q : ℕ} (hk : 0 < k)
    (p : ∀ i, Measure (Letters i)) [∀ i, IsProbabilityMeasure (p i)]
    (hp : ∀ i a, 0 < p i {a})
    (L : ∀ i, Letters i → T i →L[ℝ] T i) (b : ∀ i, Letters i → T i)
    (code : ∀ i, (ℕ → Letters i) → T i) (hE : ∀ i, Measurable (code i))
    (rec : ∀ i x, code i x = b i (x 0) + L i (x 0) (code i (fun j => x (j+1))))
    (d : ∀ i, Letters i → ℝ) (hd : ∀ i a, 0 < d i a)
    (hL : ∀ i a x, ‖L i a x‖ = exp (-d i a)*‖x‖)
    (coded : Continuous (RealStopGeometry.eval code))
    (e : (∀ i, T i) ≃L[ℝ] F) (basis : Module.Basis (Fin m) ℝ Z)
    (G : (∀ i,T i) → Z) (mG : Measurable G) (U : Set (∀ i,T i)) (oU : IsOpen U)
    (analytic : AnalyticOnNhd ℝ G U)
    (upper : ∀ y ∈ U, Module.finrank ℝ (fderiv ℝ G y).range ≤ q+k)
    (max' : ∃ x ∈ U, Module.finrank ℝ (fderiv ℝ G x).range = q+k)
    (V : ι → Submodule ℝ (∀ i,T i)) (whole : ι) (all : V whole = ⊤)
    (h : ι → ℝ) (hw : h whole = 0) (pos : ∀ i, i ≠ whole → 0 < h i) (t : ℝ) (hkt : (k : ℝ) < t)
    (source : ∀ i, ∃ x ∈ U, t ≤ OriginalAnalyticRankTests.rankOn G (V i) x + h i)
    (dim : ((∀ i,T i) →L[ℝ] (Fin k → ℝ)) → ℝ)
    (joint : ((∀ i,T i) →L[ℝ] (Option (Fin k) → ℝ)) → ℝ)
    (hl : LowerSemicontinuous dim)
    (hex : ∀ P : (∀ i,T i) →L[ℝ] (Fin k → ℝ),
      exactLocal (((addressLaw p).map (eval code)).map P) (dim P))
    (hlJ : LowerSemicontinuous joint)
    (hexJ : ∀ P : (∀ i,T i) →L[ℝ] (Option (Fin k) → ℝ),
      exactLocal (((addressLaw p).map (eval code)).map P) (joint P))
    (low : ∀ M i, dim M ≤ OriginalChartStrictness.rk M (V i) + h i)
    (minD : ∀ M, ∃ i, dim M = OriginalChartStrictness.rk M (V i) + h i)
    (minJ : ∀ M, ∃ i, joint M = OriginalChartStrictness.rk M (V i) + h i)
    (s : ℝ)
    (span : ∀ i, affineSpan ℝ (Set.range (code i)) = ⊤)
    (conn : IsPreconnected U) :
    let E' := RealStopGeometry.eval code
    let μ := addressLaw p
    let ξ := μ.map E'
    let ρ := (ξ.restrict U).map G
    exactLocal ξ s → exactLocal ρ t →
    let Good := fun K : Submodule ℝ Z =>
      OriginalProjectedPieces.PlaneLaw (fun Vs : Set (Rect Letters) => {w : Sync Letters // First Vs w})
        (ξ.restrict U) G (G ∘ E') (fun _ w => μ.restrict (fibre w.val)) (t-k) (s-k) K
    t ≤ ((q+k : ℕ) : ℝ) ∧
    OriginalCountablePlanes.Except k ((k*(m-k)+k-⌈t⌉₊ : ℕ) : ℝ≥0∞)
      ((k*(m-k)-q : ℕ) : ℝ≥0∞) (OriginalPlaneSetPassage.Good ρ (t-k)) ∧
    ∃ (W : OriginalPlaneAtlas.Index m k → ι → Submodule ℝ Z)
      (L' : OriginalPlaneAtlas.Index m k → Set (ι × ℕ)) (R : Set (Z →L[ℝ] Z)),
      let Bad := ⋃ (j : OriginalPlaneAtlas.Index m k) (l : L' j),
        OriginalGlobalSchubert.variety k (W j l.val.1) l.val.2
      (∀ j (l : L' j), dimH (OriginalGlobalSchubert.variety k (W j l.val.1) l.val.2) ≤
        ((k*(m-k)-(k-l.val.2)*(Module.finrank ℝ (W j l.val.1)-l.val.2) : ℕ) : ℝ≥0∞)) ∧
      dimH Bad ≤ ((k*(m-k)-(⌈t⌉₊-k) : ℕ) : ℝ≥0∞) ∧
      MeasurableSet R ∧ dimH R ≤ ((k*(m-k)-q : ℕ) : ℝ≥0∞) ∧
      dimH (Bad ∪ R) ≤ ((k*(m-k)-(⌈t⌉₊-k) : ℕ) : ℝ≥0∞) ∧
      dimH (exceptional k Good) ≤ ((k*(m-k)-(⌈t⌉₊-k) : ℕ) : ℝ≥0∞) ∧
      ∀ K : Submodule ℝ Z, Module.finrank ℝ K = k → K.starProjection ∉ Bad ∪ R → Good K := by
  classical
  intro E' μ ξ ρ sourceED imageED Good
  letI : MeasurableSpace (F →L[ℝ] Target k) := borel _
  letI : BorelSpace (F →L[ℝ] Target k) := ⟨rfl⟩
  let pad : ∀ i, Letters i := fun i => Classical.choice inferInstance
  have full := OriginalAddressSpan.rows code (fun i _ => pad i) span
  obtain ⟨B,hB⟩ := Finite.exists_le (fun a : Σ i, Letters i =>
    max (d a.1 a.2) (d a.1 a.2)⁻¹)
  let A := max 1 B
  have hA : 0 < A := one_pos.trans_le (le_max_left ..)
  have hmin := inv_pos.mpr hA
  have hsmall (i) (a) : A⁻¹ ≤ d i a :=
    (inv_le_comm₀ hA (hd i a)).mpr
      ((le_max_right ..).trans ((hB ⟨i,a⟩).trans (le_max_right ..)))
  have hmax (i) (a) : d i a ≤ A :=
    (le_max_left ..).trans ((hB ⟨i,a⟩).trans (le_max_right ..))
  obtain ⟨M,hM⟩ := (isCompact_univ.image coded).isBounded.exists_norm_le
  have hr (a : Addr Letters) : ‖eval code a‖ ≤ max M 0 :=
    (hM _ (mem_image_of_mem _ (mem_univ a))).trans (le_max_left ..)
  have ht := image_bound upper hw source
  have hq : 1 ≤ q := by
    have bound : k < q+k := Nat.cast_lt.mp (hkt.trans_le ht)
    omega
  obtain ⟨x,_,hx⟩ := show ∃ y ∈ U, Module.finrank ℝ (fderiv ℝ G y).range = q+k from max'
  have hdim : k < Module.finrank ℝ F := by
    have hF := (fderiv ℝ G x).toLinearMap.finrank_range_le.trans_eq e.toLinearEquiv.finrank_eq
    have hi : k < q+k := by omega
    exact hi.trans_le (hx.symm.le.trans hF)
  have hqb : q ≤ k*(m-k) := by
    have hz : Module.finrank ℝ Z = m := by simpa using Module.finrank_eq_card_basis basis
    have hi := (Submodule.finrank_le (fderiv ℝ G x).range).trans_eq hz
    exact le_trans (by omega : q ≤ m-k) (Nat.le_mul_of_pos_left _ hk)
  obtain ⟨hi,grid⟩ := GridJump.source_inputs p hp L b code hE rec d hmin hsmall pad hL hr dim hl hex
  obtain ⟨hj,gridJ⟩ := GridJump.source_inputs p hp L b code hE rec d hmin hsmall pad hL hr joint hlJ hexJ
  have hsc : LowerSemicontinuous fun P : F →L[ℝ] Target k =>
      dim ((EuclideanTailCap.supMap k).comp (P.comp e.toContinuousLinearMap)) := by
    exact hl.comp (continuous_const.clm_comp (continuous_id.clm_comp continuous_const))
  have hscJ : LowerSemicontinuous fun z : (F →L[ℝ] Target k) × sphere (0:F) 1 =>
      joint ((join ((EuclideanTailCap.supMap k).comp z.1)
        (innerSL ℝ z.2.val)).comp e.toContinuousLinearMap) := by
    let f := fun z : (F →L[ℝ] Target k) × sphere (0:F) 1 =>
      ((EuclideanTailCap.supMap k).comp z.1,innerSL ℝ z.2.val)
    have hf : Continuous f := by
      apply Continuous.prodMk
      · exact continuous_const.clm_comp continuous_fst
      · exact (innerSL ℝ).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have hrow := (PhysicalJointRows.assemble (F:=F) k).toContinuousLinearMap.continuous.comp hf
    exact hlJ.comp (hrow.clm_comp continuous_const)
  obtain ⟨W,L',R,each,hdBad,mR,hdR,law⟩ :=
    OriginalGrassmannMeasure.measure_fromProduct hk p L b code hE rec d hL hmin hsmall hA.le hmax
      pad (max M 0) (le_max_right ..) hr e hdim hq hqb basis G mG U oU analytic coded upper max'
      V whole all h hw pos t source dim joint hsc hscJ hi hj low minD minJ s hp full conn
      grid gridJ sourceED imageED
  have approx :=
    OriginalProjectedApproximant.source_fromProduct hk p L b code hE rec d hL hmin hsmall hA.le hmax
      pad (max M 0) (le_max_right ..) hr e hdim hq hqb basis G mG U oU analytic coded upper max'
      V whole all h hw pos t source dim joint hsc hscJ hi hj low minD minJ s hp full conn
      grid gridJ sourceED imageED
  have hc : k < ⌈t⌉₊ := Nat.lt_ceil.mpr hkt
  rw [show k*(m-k)-(⌈t⌉₊-k) = k*(m-k)+k-⌈t⌉₊ by omega] at approx
  obtain ⟨hunion,hexceptional⟩ := combined (Good:=Good) ht hdBad hdR law
  exact ⟨ht,approx,W,L',R,each,hdBad,mR,hdR,hunion,hexceptional,law⟩

end ConditionalPowers.ProductProjection
