import CutOverlaps.FractionUniform
import CutOverlaps.SmoothLower

/-! A single bounded observable underestimates all later
pointwise information values. Its loss in mean can be chosen
arbitrarily small. -/

noncomputable section
open Set MeasureTheory Filter
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Cells Ω} {δ ε : ℝ}

omit [IsProbabilityMeasure μ] in
theorem soft_cap (hd : 0 < δ) (x : Ω) :
    soft μ X Y δ x ≤ max 0 (bits δ) :=
  max_le_max le_rfl (bit_order hd (le_add_of_nonneg_left (fraction_nonneg _ _ _ _)))

theorem soft_restrict (hd : 0 < δ) {G : Set Ω} (mG : MeasurableSet G) :
    entropy μ univ X Y ≤ (∫ x, G.indicator (soft μ X Y δ) x ∂μ) +
      μ.real Gᶜ * max 0 (bits δ) + (δ/Real.log 2)*X.parts.card := by
  have it := (soft_known (μ := μ) (X := X) (Y := Y) (δ := δ)).integrable μ
  refine (soft_mean hd).trans (add_le_add ?_ le_rfl)
  rw [integral_indicator mG,←integral_add_compl mG it,←smul_eq_mul,←setIntegral_const]
  exact add_le_add le_rfl (setIntegral_mono_on it.integrableOn
    (integrable_const _).integrableOn mG.compl (fun x _ => soft_cap hd x))

theorem floor_budget (N : ℕ) (he : 0 < ε) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ η*max 0 (bits δ) + (δ/Real.log 2)*N ≤ ε := by
  let δ := (ε/2 / ((N:ℝ)+1))*Real.log 2
  have hd : 0 < δ := mul_pos (by positivity) log_two_pos
  let C := max 0 (bits δ)
  have nn : 0 ≤ C := le_max_left _ _
  have h₁ : (δ/Real.log 2)*N ≤ ε/2 := by
    unfold δ
    rw [mul_div_cancel_right₀ _ log_two_pos.ne']
    refine (mul_le_mul_of_nonneg_left (show (N:ℝ) ≤ N+1 by linarith) (by positivity)).trans ?_
    exact (div_mul_cancel₀ _ (by positivity)).le
  let η := ε/2/(C+1)
  refine ⟨δ,η,hd,by unfold η; positivity,?_⟩
  have h₂ : η * C ≤ ε/2 := by
    refine (mul_le_mul_of_nonneg_left (show C ≤ C+1 by linarith) (show 0 ≤ η by
      unfold η; positivity)).trans ?_
    exact (div_mul_cancel₀ _ (by positivity)).le
  exact (add_le_add h₂ h₁).trans_eq (add_halves _)

theorem stable_floor (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Cells Ω)
    {D : ℕ → Cells Ω} (inc : ∀ i j : ℕ, i ≤ j → (D j).refines (D i)) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ (f : Ω → ℝ) (C : ℝ),
      Measurable f ∧ Integrable f μ ∧ (∀ x, 0 ≤ f x ∧ f x ≤ C) ∧
      entropy μ univ X (D n) ≤ (∫ x, f x ∂μ) + ε ∧
      ∀ j ≥ n, ∀ᵐ x ∂μ, f x ≤ score μ univ X (D j) x := by
  obtain ⟨δ,η,hd,hη,price⟩ := floor_budget X.parts.card he
  filter_upwards [stable_chance μ X inc hd hη] with n ready
  obtain ⟨G,mG,small,all⟩ := ready
  let f := G.indicator (soft μ X (D n) δ)
  refine ⟨f,max 0 (bits δ),soft_known.measurable.indicator mG,
    (soft_known.integrable μ).indicator mG,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ G
    · rw [show f x = soft μ X (D n) δ x from indicator_of_mem hx _]
      exact ⟨le_max_left _ _,soft_cap hd x⟩
    rw [show f x = 0 from indicator_of_notMem hx _]
    exact ⟨le_rfl,le_max_left _ _⟩
  · refine (soft_restrict hd mG).trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl ((add_le_add
      (mul_le_mul_of_nonneg_right small (le_max_left _ _)) le_rfl).trans price)
  intro j high
  filter_upwards [score_nonnegative μ X (D j),Angles.live_ae μ ((D j).pair X),
    live_chance μ X (D j)] with x nn live pos
  by_cases hx : x ∈ G
  · rw [show f x = soft μ X (D n) δ x from indicator_of_mem hx _]
    refine max_le nn ?_
    rw [score_chance μ X (D j) live]
    exact bit_order pos (all x hx j high)
  rw [show f x = 0 from indicator_of_notMem hx _]
  exact nn

end CutOverlaps.Cells
