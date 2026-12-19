import ProductFibres.LayerScales

/-! Finite partitions of the logarithmic scale for product laws. -/
noncomputable section
namespace ProductFibres.Layers
open MeasureTheory Metric Filter Topology Set Blocks Stop
open ConditionalPowers.FibreMeasure
open scoped ENNReal

/-- All geometric inputs to the recursion follow from the invariant laws.
The cited dimension, semicontinuity and one-scale results are explicit.
The observation spaces may have different dimensions. -/
theorem from_product_laws
    {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    [∀ i, FiniteDimensional ℝ (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {J : I → Type*} [∀ i, Fintype (J i)]
    {F : Type*} [Fintype F] [Nonempty F] {Y : F → Type*}
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    [∀ i, SecondCountableTopology (Y i)] [∀ i, HasBesicovitchCovering (Y i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ∀ i, J i → ℝ≥0∞) (hp : ∀ i a, 0 < p i a)
    (A : ∀ i, J i → X i ≃L[ℝ] X i) (b : ∀ i, J i → X i)
    (hs : ∀ i, μ i = ∑ a, p i a • (μ i).map (fun z => b i a + A i a z))
    (c : ∀ i, J i → ℝ) (hc : ∀ i a, 0 < c i a) (hc' : ∀ i a, c i a < 1)
    (hA : ∀ i a x, ‖A i a x‖ = c i a * ‖x‖)
    (D : ∀ j, ((∀ i, X i) →L[ℝ] Y j) → ℝ)
    (hex : ∀ j (P : (∀ i, X i) →L[ℝ] Y j), exactLocal ((Measure.pi μ).map P) (D j P))
    (hl : ∀ j, LowerSemicontinuous (D j))
    (hdel : ∀ j (v : ℝ) (T : Set ((∀ i, X i) →L[ℝ] Y j)), IsCompact T →
      (∀ P ∈ T, v < D j P) → Splice.powers (Measure.pi μ) T v)
    (u : F → ℝ) {S : ∀ j, Set ((∀ i, X i) →L[ℝ] Y j)}
    (hS : ∀ j, IsCompact (S j)) (hD : ∀ j, ∀ P ∈ S j, u j < D j P) :
    ∀ ρ : ℝ, 0 < ρ → partitions (Measure.pi μ) S u ρ := by
  obtain ⟨d,R,hd,hd',hR,hR',hc₀,hc₁⟩ := contractions c hc hc'
  obtain ⟨K,hk,hK⟩ := compact_support μ p A b hs c hA hR hR' hc₁
  let G := (subgroup A : Set (Frame (∀ i, X i)))
  let L := max 1 d⁻¹
  have hw : ∀ᶠ t in 𝓝[>] (0:ℝ), Splice.stopped (Measure.pi μ) G L t := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with t ht ht'
    exact crossings μ p A b hs c hA hd hR hc₀ hc₁ hd' hR' ht (le_of_lt ht')
  apply continuous_layers hk.isBounded hK (show 0 < L by unfold L; positivity) hw D hl
    _ u (fun j v T h₁ h₂ => (hdel j v T h₁ h₂).uniform) hS hD
  intro j C hC P
  have hm : C.val ∈ closure (Units.val '' G) :=
    image_closure_subset_closure_image Units.continuous_val ⟨C,hC.2,rfl⟩
  exact frame_dimension μ p hp A b hs (D j) (hex j) (hl j) C hm P

/-- Two observations. The same retained measure works for every real
θ in the closed unit interval, even θ chosen as a function of R. -/
theorem partitions.moving
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {Y : Bool → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    {μ : Measure E} {u : Bool → ℝ} {S : ∀ i, Set (E →L[ℝ] Y i)}
    {ρ : ℝ} (hρ : ρ ≤ 1) (h : partitions μ S u ρ) :
    ∃ H B a : ℝ, 0 < H ∧ 0 < B ∧ 0 < a ∧ ∀ᶠ R : ℝ in atTop,
      ∀ P : ∀ i, E →L[ℝ] Y i, (∀ i, P i ∈ S i) →
      ∃ ξ : Measure E, ξ ≤ μ ∧ 1 - ξ.real univ ≤ H*R^(-a) ∧
        ∀ θ ∈ Icc (0:ℝ) 1, ∀ y : ∀ i, Y i,
          ξ.real ((P true ⁻¹' closedBall (y true) R⁻¹) ∩
            (P false ⁻¹' closedBall (y false) (R^(-θ)))) ≤
          B*R^(-((1-θ)*u true+θ*u false)) := by
  obtain ⟨H,B,a,hH,hB,ha,hg⟩ := h
  refine ⟨H,B,a,hH,hB,ha,?_⟩
  filter_upwards [hg] with R hR
  intro P hP
  obtain ⟨ξ,hξ,hl,hc⟩ := hR P hP
  refine ⟨ξ,hξ,hl,?_⟩
  intro θ hθ y
  let order : Bool → ℕ := fun i => if i then 1 else 0
  let width : Bool → ℝ := fun i => if i then 1-θ else θ
  have hn : ∀ i, 0 ≤ width i := by
    rintro (_|_)
    · exact hθ.1
    · exact sub_nonneg.mpr hθ.2
  have hsum : (∑ i, width i) = 1 := by simp [width]
  have he : elapsed order width true = 1 := by simp [elapsed,order,width]
  have hf : elapsed order width false = θ := by simp [elapsed,order,width]
  have hw : window P y (fun i => R^(-elapsed order width i)) =
      (P true ⁻¹' closedBall (y true) R⁻¹) ∩
      (P false ⁻¹' closedBall (y false) (R^(-θ))) := by
    ext x
    simp [window,he,hf,Real.rpow_neg_one,and_comm]
  have h' := hc order width hn (hρ.trans_eq hsum.symm) hsum.le y
    (fun i => R^(-elapsed order width i)) (fun _ _ => le_rfl)
  rw [hw,Fintype.sum_bool] at h'
  exact h'

end ProductFibres.Layers
