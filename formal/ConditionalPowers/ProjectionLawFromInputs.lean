import ConditionalPowers.OriginalGrassmannMeasure
import ConditionalPowers.ProjectionInputs
import ConditionalPowers.ProjectionExceptionalSet

/-! The orthogonal projection theorem from the two projected dimensions.
Both uniform grid estimates and both frame identities follow from the
original address law. -/
noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Set Metric Real
open scoped ENNReal
namespace ConditionalPowers.ProjectionLawFromInputs
open OrdinaryStop TransferStops BernoulliPrepend RealStopGeometry
  FirstGoodCylinders QuantifiedCylinders FibreMeasure PhysicalJointRows
  OriginalGrassmannMeasure ProjectionExceptionalSet

private theorem duration_bounds {I : Type*} [Fintype I]
    {A : I → Type*} [∀ i, Fintype (A i)] (d : ∀ i, A i → ℝ)
    (hd : ∀ i a, 0 < d i a) :
    ∃ c B : ℝ, 0 < c ∧ (∀ i a, c ≤ d i a) ∧ 0 ≤ B ∧ (∀ i a, d i a ≤ B) := by
  classical
  let s := insert (1:ℝ) (Finset.univ.image fun z : Σ i, A i => d z.1 z.2)
  have h1 : 1 ∈ s := Finset.mem_insert_self _ _
  have hs : s.Nonempty := ⟨1,h1⟩
  have hmem (i : I) (a : A i) : d i a ∈ s :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i,a⟩,Finset.mem_univ _,rfl⟩)
  have hpos : ∀ x ∈ s, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact zero_lt_one
    · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
      exact hd z.1 z.2
  exact ⟨s.min' hs,s.max' hs,hpos _ (Finset.min'_mem _ _),
    fun i a => Finset.min'_le _ _ (hmem i a),
    (hpos _ (Finset.max'_mem _ _)).le,fun i a => Finset.le_max' _ _ (hmem i a)⟩

private theorem rank_bounds {X F Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {m k q : ℕ} (hk : 0 < k) (hq : 1 ≤ q)
    (e : X ≃L[ℝ] F) (basis : Module.Basis (Fin m) ℝ Z)
    (P : X →L[ℝ] Z) (hm : Module.finrank ℝ P.range = q+k) :
    k < Module.finrank ℝ F ∧ q ≤ k*(m-k) := by
  have dimZ : Module.finrank ℝ Z = m := by simpa using Module.finrank_eq_card_basis basis
  have hZ := (Submodule.finrank_le P.range).trans_eq dimZ
  have hX := P.toLinearMap.finrank_range_add_finrank_ker
  have he := e.toLinearEquiv.finrank_eq
  have hf : q+k ≤ Module.finrank ℝ X := by
    rw [← hm]
    exact (Nat.le_add_right _ _).trans_eq hX
  exact ⟨by omega,le_trans (by omega : q ≤ m-k) (Nat.le_mul_of_pos_left _ hk)⟩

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
  [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)]

/-- Theorem 1.1 for the nonlinear measure assertion. The original linear
projections, ordinary and augmented by one row, have exact dimension
and lower semicontinuous dimension functions. The conclusion uses the
actual planes in the projector gap metric, with one exceptional cover
for the piecewise regular densities and both conditional dimensions. -/
theorem measure {ι : Type*} [Countable ι] {m k q : ℕ} (hk : 0 < k) (hq : 1 ≤ q)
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
    (h : ι → ℝ) (hw : h whole = 0) (pos : ∀ i, i ≠ whole → 0 < h i) (t : ℝ)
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
    (frostman : ∀ K : Set (TubeGridLabels.E (k*(m-k))), MeasurableSet K →
      ((k*(m-k)-q : ℕ) : ℝ≥0∞) < dimH K →
      ∃ ν : Measure (TubeGridLabels.E (k*(m-k))), IsProbabilityMeasure ν ∧
        (∀ᵐ a ∂ν, a ∈ K) ∧ ∃ c γ : ℝ, 0 < γ ∧ ∀ a r, 0 < r → r ≤ 1 →
          ν.real (ball a r) ≤ c*r^(((k*(m-k)-q : ℕ) : ℝ)+γ)) :
    let E' := RealStopGeometry.eval code
    let μ := addressLaw p
    let ξ := μ.map E'
    let ρ := (ξ.restrict U).map G
    (∀ f : (∀ i,T i) → ℝ, AnalyticOnNhd ℝ f U → (∃ z ∈ U, f z ≠ 0) →
      ∀ᵐ x ∂ξ.restrict U, f x ≠ 0) →
    exactLocal ξ s → exactLocal ρ t →
    let Good := fun K : Submodule ℝ Z =>
      OriginalProjectedPieces.PlaneLaw (fun Vs : Set (Rect Letters) => {w : Sync Letters // First Vs w})
        (ξ.restrict U) G (G ∘ E') (fun _ w => μ.restrict (fibre w.val)) (t-k) (s-k) K
    t ≤ ((q+k : ℕ) : ℝ) ∧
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
  intro E' μ ξ ρ zero sourceED imageED Good
  letI : MeasurableSpace (F →L[ℝ] Target k) := borel _
  letI : BorelSpace (F →L[ℝ] Target k) := ⟨rfl⟩
  let pad : ∀ i, Letters i := fun i => Classical.choice inferInstance
  obtain ⟨bmin,B,hmin,hsmall,hB,hmax⟩ := duration_bounds d hd
  obtain ⟨M,hM⟩ := (isCompact_univ.image coded).isBounded.exists_norm_le
  have hr (a : Addr Letters) : ‖eval code a‖ ≤ max M 0 :=
    (hM _ (mem_image_of_mem _ (mem_univ a))).trans (le_max_left ..)
  have hmax' := max'
  obtain ⟨x,_,hx⟩ := hmax'
  obtain ⟨hdim,hqb⟩ := rank_bounds hk hq e basis _ hx
  have ht := image_bound upper hw source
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
    OriginalGrassmannMeasure.measure hk p L b code hE rec d hL hmin hsmall hB hmax pad
      (max M 0) (le_max_right ..) hr e hdim hq hqb basis G mG U oU analytic coded upper max' V whole all
      h hw pos t source dim joint hsc hscJ hi hj low minD minJ s frostman grid gridJ zero sourceED imageED
  obtain ⟨hunion,hexceptional⟩ := combined (Good:=Good) ht hdBad hdR law
  exact ⟨ht,W,L',R,each,hdBad,mR,hdR,hunion,hexceptional,law⟩

#print axioms measure
end ConditionalPowers.ProjectionLawFromInputs
