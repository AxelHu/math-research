import SharpCritical.Selection

/-! A bound on volume in horizontal output strips forces a local bound on
linear tubes at a positive family of density points in the source. -/

noncomputable section

namespace SharpCritical

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal NNReal

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A tube centred at an arbitrary displacement in the linearized output. -/
def tube (x : X) (A : X →L[ℝ] U) (h δ : ℝ) (b : U) : Set X :=
  closedBall x h ∩ (fun z => A (z - x)) ⁻¹' closedBall b (δ * h)

theorem isClosed_tube (x : X) (A : X →L[ℝ] U) (h δ : ℝ) (b : U) :
    IsClosed (tube x A h δ b) :=
  isClosed_closedBall.inter (isClosed_closedBall.preimage
    (A.continuous.comp (continuous_id.sub continuous_const)))

theorem tube_linearization {x : X} {L : X → U} {A : X →L[ℝ] U}
    (hA : HasFDerivAt L A x) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ b, tube x A h δ b ⊆
      L ⁻¹' closedBall (L x + b) ((2 * δ) * h) := by
  obtain ⟨η, hη, he⟩ := Metric.eventually_nhds_iff.mp (hA.isLittleO.def hδ)
  filter_upwards [(gt_mem_nhds hη).filter_mono nhdsWithin_le_nhds] with h hh
  intro b z hz
  have hz1 := mem_closedBall.mp hz.1
  have hz2 : dist (A (z - x)) b ≤ δ * h := mem_closedBall.mp hz.2
  have herror : ‖L z - L x - A (z - x)‖ ≤ δ * ‖z - x‖ := he (hz1.trans_lt hh)
  rw [dist_eq_norm] at hz1 hz2
  rw [mem_preimage, mem_closedBall, dist_eq_norm, ← sub_sub]
  calc
    ‖L z - L x - b‖ = ‖(L z - L x - A (z - x)) + (A (z - x) - b)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ ‖L z - L x - A (z - x)‖ + ‖A (z - x) - b‖ := norm_add_le _ _
    _ ≤ δ * h + δ * h :=
      add_le_add (herror.trans (mul_le_mul_of_nonneg_left hz1 hδ.le)) hz2
    _ = (2 * δ) * h := by ring

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [HasBesicovitchCovering X] {P : Measure X} [IsFiniteMeasure P]

omit [NormedSpace ℝ X] in
theorem ae_small_complement {S : Set X} (hS : MeasurableSet S) :
    ∀ᵐ x ∂P, x ∈ S → ∀ t : ℝ, 0 < t →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), P.real (Sᶜ ∩ closedBall x h) ≤ t * P.real (closedBall x h) := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet P hS.compl]
    with x hx
  intro hxs t ht
  rw [indicator_of_notMem (notMem_compl_iff.mpr hxs)] at hx
  filter_upwards [hx.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr ht))] with h hr
  have hh : P (Sᶜ ∩ closedBall x h) ≤ ENNReal.ofReal t * P (closedBall x h) := by
    by_cases hz : P (closedBall x h) = 0
    · exact (measure_mono inter_subset_right).trans (hz.le.trans (zero_le _))
    · exact (ENNReal.div_le_iff hz (measure_ne_top P _)).mp (le_of_lt hr)
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _)) hh
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le] at hreal
  exact hreal

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  [P.InnerRegularCompactLTTop] {m : Measure Y} [IsFiniteMeasureOnCompacts m]
  {K : Set X} {F : X → Y} {L : X → U} {A : X → X →L[ℝ] U}
  {D L₀ V₀ : ℝ} {r : ℕ}

/-- The compact-section estimate in the horizontal output coordinates.
In the application it follows by Yomdin's rank-zero bound on each vertical slice. -/
def HorizontalBound (m : Measure Y) (K : Set X) (F : X → Y) (L : X → U)
    (V₀ D : ℝ) (r : ℕ) : Prop :=
  ∀ x ∈ K, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ (B : Set X), IsCompact B →
    B ⊆ K → B ⊆ closedBall x h → ∀ (δ : ℝ), 0 < δ → ∀ b,
      B ⊆ L ⁻¹' closedBall b (δ * h) → m.real (F '' B) ≤ V₀ * δ ^ r * h ^ D

/-- All centres are controlled at the same scales. The scale threshold may depend
on the source point and the relative width, but the constant is uniform. -/
def LocalTubes (P : Measure X) (A : X → X →L[ℝ] U) (D : ℝ) (r : ℕ) (C : ℝ)
    (x : X) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ b : U,
    P.real (tube x (A x) h δ b) ≤ C * δ ^ r * h ^ D

theorem local_tube_bound (hK : IsCompact K) (hF : Measurable F) (hc : ContinuousOn F K)
    (hac : m.restrict (F '' K) ≪ (P.restrict K).map F) (hpos : 0 < m (F '' K))
    (hd : ∀ x ∈ K, HasFDerivAt L (A x) x)
    (hball : ∀ x ∈ K, ∀ᶠ h in 𝓝[>] (0 : ℝ), P.real (closedBall x h) ≤ L₀ * h ^ D)
    (hhor : HorizontalBound m K F L V₀ D r) (hl : 0 < L₀) (hv : 0 ≤ V₀) :
    ∃ S ⊆ K, IsCompact S ∧ 0 < P S ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᵐ x ∂P, x ∈ S → LocalTubes P A D r C x := by
  obtain ⟨S, hSK, hS, hPS, M, hM, hvol⟩ := positive_piece hK hF hc hac hpos
  refine ⟨S, hSK, hS, hPS, M * V₀ * 2 ^ r + L₀, by positivity, ?_⟩
  filter_upwards [ae_small_complement (P := P) hS.measurableSet] with x hx
  intro hxs δ hδ
  have hxk := hSK hxs
  filter_upwards [hhor x hxk, hball x hxk, tube_linearization (hd x hxk) hδ,
    hx hxs (δ ^ r) (pow_pos hδ _)] with h hh hb hd' hsmall
  intro b
  let T := tube x (A x) h δ b
  let B := S ∩ T
  have hB : IsCompact B := hS.inter_right (isClosed_tube _ _ _ _ _)
  have hsub : B ⊆ S := inter_subset_left
  have ht : T ⊆ closedBall x h := inter_subset_left
  have hcap := hh B hB (hsub.trans hSK) (inter_subset_right.trans ht)
    (2 * δ) (by positivity) (L x + b) (inter_subset_right.trans (hd' b))
  have hcover : T ⊆ B ∪ (Sᶜ ∩ closedBall x h) := by
    intro z hz
    by_cases hs : z ∈ S
    · exact Or.inl ⟨hs, hz⟩
    · exact Or.inr ⟨hs, ht hz⟩
  calc
    _ ≤ P.real B + P.real (Sᶜ ∩ closedBall x h) :=
      (measureReal_mono hcover).trans (measureReal_union_le _ _)
    _ ≤ M * (V₀ * (2 * δ) ^ r * h ^ D) + δ ^ r * (L₀ * h ^ D) :=
      add_le_add ((hvol B hsub hB).trans (mul_le_mul_of_nonneg_left hcap hM.le))
        (hsmall.trans (mul_le_mul_of_nonneg_left hb (pow_pos hδ _).le))
    _ = (M * V₀ * 2 ^ r + L₀) * δ ^ r * h ^ D := by rw [mul_pow]; ring

end SharpCritical
