import PeakCoeff.Digits.AlternatingLaw

/-! The two-cycle supports the unique maximizing invariant probability
throughout the certified interval, including at its central phase. -/

noncomputable section
namespace PeakDigits
open MeasureTheory Filter Real

theorem invariant_bound {s : ℕ} {δ : ℝ} (hs : 3≤s) (hd : Certified s δ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : MeasurePreserving (circleMap s) μ μ) :
    (∫ z,cos (z+δ) ∂μ) ≤ cos (contact s)*cos δ ∧
    ((∫ z,cos (z+δ) ∂μ) = cos (contact s)*cos δ ↔ μ=alternating s) := by
  have hn : 0 ≤ᶠ[ae μ] (fun z => cost s δ z (circleMap s z)) := by
    filter_upwards [circle_support h] with z hz
    exact (cost_bound hs hd hz (principal_mem _) (circle_jump s z)).1
  obtain ⟨hi,he⟩ := cost_average h δ
  have h₀ := integral_nonneg_of_ae hn
  rw [he] at h₀
  refine ⟨sub_nonneg.mp h₀,?_⟩
  rw [eq_comm,←sub_eq_zero,←he,integral_eq_zero_iff_of_nonneg_ae hn hi]
  constructor
  · intro hh
    apply alternating_unique hs h
    filter_upwards [circle_support h,hh] with z hz hcost
    exact ((cost_bound hs hd hz (principal_mem _) (circle_jump s z)).2 hcost).1
  · rintro rfl
    filter_upwards [alternating_support s] with z hz
    change cost s δ z (circleMap s z)=0
    rw [circle_flip hs hz,cost_contact hs δ hz]

theorem unique_maximum {s : ℕ} (hs : 3≤s) :
    ∃ ε>0, ∀ δ : ℝ, |δ|<ε →
      MeasurePreserving (circleMap s) (alternating s) (alternating s) ∧
      (∫ z,cos (z+δ) ∂alternating s) = cos (π/((s:ℝ)+1))*cos δ ∧
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], MeasurePreserving (circleMap s) μ μ →
        μ≠alternating s → (∫ z,cos (z+δ) ∂μ) < cos (π/((s:ℝ)+1))*cos δ := by
  obtain ⟨ε,hε,h⟩ := certified_near hs
  refine ⟨ε,hε,fun δ hδ => ?_⟩
  have ha := alternating_invariant hs
  refine ⟨ha,(invariant_bound hs (h δ hδ) _ ha).2.mpr rfl,?_⟩
  intro μ _ hm hne
  obtain ⟨hl,he⟩ := invariant_bound hs (h δ hδ) μ hm
  exact lt_of_le_of_ne hl (fun e => hne (he.mp e))

end PeakDigits
