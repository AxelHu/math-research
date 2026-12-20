import RankTwoDynamics.FanLaw

/-! Simultaneous attainment of all three optimal distance coefficients
at each prescribed positive internal mass. The denominators in the
statement are positive, including for immediate absorption at mass one. -/

noncomputable section

namespace LinearRate.RankTwo.Fan

open AnalyticSpectrum.Uncross MeasureTheory

theorem sharp_coefficients {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    ∃ (μ : ProbabilityMeasure Fan) (x y : Fan), TopPair μ D x y ∧ Diffuse μ D ∧
      internal D μ = r ∧ prob μ = r^2 ∧ op.remaining μ 0 = r ∧
      let d := chainOrPair r (point μ x) (point μ y)
      let B := pairPrice r (point μ x) (point μ y)
      d = r ∧ B = r ∧ (2*prob μ - op.remaining μ 0 ^ 2)/d = r ∧
      (Real.sqrt (2*prob μ) - op.remaining μ 0)/d = Real.sqrt 2 - 1 ∧
      (prob μ * stepFactor (prob μ) - prob (op.uncross μ))/(prob μ * B^2) =
        (2-Real.sqrt 2)/r - 1/2 := by
  obtain ⟨μ,hm,hx⟩ := diffuse_law hr.le hu
  have he : prob μ = r^2 := (diffuse_prob μ D op hd rank_two hx).trans (congrArg (· ^ 2) hm)
  have hp : 0 < prob μ := he.symm ▸ sq_pos_of_pos hr
  obtain ⟨x,y,ht⟩ := top_pair μ D op hd rank_two hp
  have hT : op.remaining μ 0 = r := (diffuse_tail μ D op hd rank_two hx 0).trans hm
  have hb := diffuse_price μ D ht hx
  rw [hm] at hb
  have hg : chainOrPair r (point μ x) (point μ y) = r := by
    rw [chainOrPair, hb, hx _ ht.first, sub_zero, min_self]
  refine ⟨μ,x,y,ht,hx,hm,he,hT,hg,hb,?_,?_,?_⟩
  · rw [hg, hT, he, div_eq_iff hr.ne']
    ring
  · rw [hg, hT, he, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_sq hr.le,
      div_eq_iff hr.ne']
    ring
  have hh := (stable_step_mass_equal μ D op hd rank_two hp ht).mpr (Or.inr hx)
  rw [hm, hb] at hh
  rw [hb, hh, div_eq_iff (mul_pos hp (sq_pos_of_pos hr)).ne']
  ring

end LinearRate.RankTwo.Fan
