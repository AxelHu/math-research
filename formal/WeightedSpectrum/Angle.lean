import WeightedSpectrum.Envelope

/-! A strict gap against any competing line occurs at a coefficient
with a maximizer strictly below spatial dimension one. We preserve
at least half of the gap. -/

noncomputable section

namespace WeightedSpectrum

open Set

variable {S : Set (ℝ × ℝ)} {c₀ y z : ℝ}

/-- A saturated maximizer at the initial coefficient excludes every
more expensive saturated point, at the initial coefficient and later. -/
theorem saturated_bound (hS : Admissible S)
    (hc₀ : 0 < c₀) {p : ℝ × ℝ}
    (h₁ : p.1 = 1) (heq : score c₀ p = envelope S c₀)
    {q : ℝ × ℝ} (hq : q ∈ S) (hq₁ : q.1 = 1)
    {c : ℝ} (hc : c₀ ≤ c) : score c q ≤ 1 - c * p.2 := by
  have h := hS.score_le hq c₀
  rw [← heq, score, score, h₁, hq₁] at h
  have hpq : p.2 ≤ q.2 :=
    le_of_mul_le_mul_left (by linarith : c₀ * p.2 ≤ c₀ * q.2) hc₀
  rw [score, hq₁]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hpq (hc₀.le.trans hc)) 1

/-- A quantitative change of coefficient. -/
theorem change_coefficient (hS : Admissible S) (hc₀ : 0 < c₀)
    (hy : y ≤ 1) (hz : 0 ≤ z) (hgap : envelope S c₀ < y - c₀ * z) :
    ∃ c ≥ c₀, ∃ p ∈ S,
      0 < p.1 ∧ p.1 < 1 ∧ score c p = envelope S c ∧
      envelope S c + (y - c₀ * z - envelope S c₀) / 2 ≤ y - c * z := by
  obtain ⟨p, hp, hpmax⟩ := hS.attain c₀
  obtain ⟨hp₁, hp₂⟩ := hS.bounds p hp
  rcases hp₁.eq_or_lt with hsat | hnot
  · let g := (y - c₀ * z - envelope S c₀) / 2
    have hg : 0 < g := by dsimp [g]; linarith
    have he : envelope S c₀ = 1 - c₀ * p.2 := by
      rw [← hpmax, score, hsat]
    have hcost : z < p.2 :=
      lt_of_mul_lt_mul_left (by linarith : c₀ * z < c₀ * p.2) hc₀.le
    have hpz := hz.trans_lt hcost
    let t := (1 + g) / p.2
    have hct : c₀ ≤ t := by
      apply (le_div_iff₀ hpz).mpr
      linarith [hS.positive c₀]
    let f : ℝ → ℝ := fun x => envelope S x - (1 - x * p.2)
    have hf : Continuous f :=
      hS.continuous.sub (continuous_const.sub (continuous_id.mul continuous_const))
    have hleft : f c₀ ≤ g := by dsimp [f]; linarith
    have hright : g ≤ f t := by
      have ht : t * p.2 = 1 + g := div_mul_cancel₀ _ hpz.ne'
      dsimp [f]
      linarith [hS.positive t]
    obtain ⟨c, hc, hc'⟩ :=
      intermediate_value_Icc hct hf.continuousOn (show g ∈ Icc (f c₀) (f t) from
        ⟨hleft, hright⟩)
    change envelope S c - (1 - c * p.2) = g at hc'
    obtain ⟨q, hq, hqmax⟩ := hS.attain c
    obtain ⟨hq₁, hq₂⟩ := hS.bounds q hq
    refine ⟨c, hc.1, q, hq, ?_, ?_, hqmax, ?_⟩
    · rw [score] at hqmax
      linarith [hS.positive c, mul_nonneg (hc₀.le.trans hc.1) hq₂]
    · apply lt_of_le_of_ne hq₁
      intro h
      have hb := saturated_bound hS hc₀ hsat hpmax hq h hc.1
      linarith
    · have h := mul_nonneg (sub_nonneg.mpr hc.1) (sub_nonneg.mpr hcost.le)
      dsimp [g] at hc'
      linarith
  · refine ⟨c₀, le_rfl, p, hp, ?_, hnot, hpmax, ?_⟩
    · rw [score] at hpmax
      linarith [hS.positive c₀, mul_nonneg hc₀.le hp₂]
    · linarith

end WeightedSpectrum
