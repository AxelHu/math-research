import ConditionalPowers.PositivePlaneImages

/-! One exceptional set for all positive-mass subsets. -/
noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Set Metric Real
open scoped ENNReal
namespace ConditionalPowers.PositiveProjectionStatement
open TransferStops BernoulliPrepend RealStopGeometry FibreMeasure
  ProjectionExceptionalSet PositivePlaneImages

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

/-- The Borel cover is fixed before choosing the set. For a set of
dimension a, the same rounded estimate only needs the witness measure
to have dimension t greater than the previous integer. Existence of
such a witness is a separate question. -/
theorem positive_projections {ι : Type*} [Countable ι] {m k q : ℕ} (hk : 0 < k)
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
    let Bad := exceptional k (good ρ)
    dimH Bad ≤ ((k*(m-k)+k-⌈t⌉₊ : ℕ) : ℝ≥0∞) ∧
    (∃ B : Set (Z →L[ℝ] Z), Bad ⊆ B ∧ MeasurableSet B ∧
      dimH B ≤ ((k*(m-k)+k-⌈t⌉₊ : ℕ) : ℝ≥0∞) ∧
      ∀ K : Submodule ℝ Z, Module.finrank ℝ K = k → K.starProjection ∉ B →
        good ρ K ∧
        (∀ S : Set Z, 0 < ρ S → 0 < planeVolume K S) ∧
        ∀ A : Set (∀ i,T i), 0 < ξ.restrict U A → 0 < planeVolume K (G '' A)) ∧
    ∀ S : Set Z, 0 < ρ S → ∀ a : ℝ, (⌈a⌉₊ : ℝ)-1 < t →
      dimH {P : Z →L[ℝ] Z | ∃ K : Submodule ℝ Z,
        Module.finrank ℝ K = k ∧ K.starProjection = P ∧ planeVolume K S = 0} ≤
        ((k*(m-k)+k-⌈a⌉₊ : ℕ) : ℝ≥0∞) := by
  classical
  intro E' μ ξ ρ zero sourceED imageED Bad
  have ht := image_bound upper hw source
  have hq : 1 ≤ q := by
    have bound : k < q+k := Nat.cast_lt.mp (hkt.trans_le ht)
    omega
  obtain ⟨_,W,L',R,_,_,_,_,_,actual,_⟩ :=
    ProjectionLawFromInputs.measure hk hq p hp L b code hE rec d hd hL coded e basis G mG U oU
      analytic upper max' V whole all h hw pos t source dim joint hl hex hlJ hexJ low minD minJ
      s frostman zero sourceED imageED
  have hc : k < ⌈t⌉₊ := Nat.lt_ceil.mpr hkt
  have eq : k*(m-k) - (⌈t⌉₊-k) = k*(m-k)+k-⌈t⌉₊ := by omega
  rw [eq] at actual
  have hbad : dimH Bad ≤ ((k*(m-k)+k-⌈t⌉₊ : ℕ) : ℝ≥0∞) := by
    refine le_trans (dimH_mono ?_) actual
    rintro _ ⟨K,hK,rfl,hfail⟩
    exact ⟨K,hK,rfl,fun h => hfail (of_plane_law h)⟩
  obtain ⟨B,hsub,mB,dimB⟩ := OriginalExceptionalHull.exists_hull Bad _ hbad
  refine ⟨hbad,⟨B,hsub,mB,dimB,?_⟩,?_⟩
  · intro K hK hmem
    have hgood : good ρ K := by
      by_contra hfail
      exact hmem (hsub ⟨K,hK,rfl,hfail⟩)
    exact ⟨hgood,fun _ hS => positive hgood hS,fun _ hA => source_positive mG hgood hA⟩
  · intro S hS a ha
    exact rounded (b:=k*(m-k)) hS hbad ha

#print axioms positive_projections
end ConditionalPowers.PositiveProjectionStatement
