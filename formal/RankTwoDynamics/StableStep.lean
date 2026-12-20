import RankTwoDynamics.StableScalar

/-! A quadratic deficit in the one-step crossing bound. We retain
both the coefficient depending on the current crossing probability
and the best coefficient that only uses the internal mass. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

def defectFactor (r p : ℝ) :=
  (2 - r - Real.sqrt (p/2)) / (2 * (r + Real.sqrt (p/2)))

theorem defectFactor_lower {r p : ℝ} (hr : 0 < r) (hp : 0 ≤ p) (hu : p ≤ r^2) :
    (2 - Real.sqrt 2)/r - 1/2 ≤ defectFactor r p := by
  let t := Real.sqrt (p/2)
  let u := Real.sqrt 2
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht' : t^2 = p/2 := Real.sq_sqrt (by positivity)
  have hu' : 0 ≤ u := Real.sqrt_nonneg _
  have hs : u^2 = 2 := Real.sq_sqrt (by norm_num)
  have hsmall : u ≤ 2 := compare_square (by norm_num) (by linarith only [hs])
  have hbound : 2*t ≤ u*r := by
    apply compare_square (by positivity)
    rw [mul_pow, mul_pow, hs]
    linarith only [ht', hu]
  have hmul := mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hsmall)
  have hh : (2-u)*(r+t) ≤ r := by
    linarith only [hmul, congrArg (fun x => x*r) hs]
  change (2-u)/r - 1/2 ≤ (2-r-t)/(2*(r+t))
  rw [le_div_iff₀ (by positivity)]
  have he : (2-u)/r * (r+t) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr, one_mul]
    exact hh
  linarith only [he]

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)

theorem positive_internal (h : D.dim ⊤ = 2) (hp : 0 < prob μ) : 0 < internal D μ := by
  rcases (internal_nonneg D μ).eq_or_lt with he | hh
  · have hs := prob_internal D μ h
    rw [← he, zero_pow (by decide : 2 ≠ 0)] at hs
    exact (hp.not_ge hs).elim
  exact hh

theorem stable_step (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (hp : 0 < prob μ)
    {x y : X} (ht : TopPair μ D x y) :
    let r := internal D μ
    let B := pairPrice r (point μ x) (point μ y)
    prob (op.uncross μ) ≤ prob μ * (stepFactor (prob μ) - defectFactor r (prob μ) * B^2) := by
  let r := internal D μ
  let B := pairPrice r (point μ x) (point μ y)
  have hr : 0 < r := positive_internal μ D h hp
  have hb (s t : X) (hc : (s,t) ∈ crossings X) :
      keep μ s * keep μ t ≤ stepFactor (prob μ) - defectFactor r (prob μ) * B^2 := by
    obtain ⟨hs, ht', _⟩ := data D h hc
    have hne : s ≠ t := fun he => hc (Or.inl he.le)
    have hB : B^2 ≤ defect r (point μ s) (point μ t) :=
      (pow_le_pow_left₀ (pairPrice_nonneg _ _ _) (least_pair μ D ht hs ht' hne) 2).trans
        (pairPrice_sq (point_pair_le μ D op hd hs ht' hne))
    have hpos : 0 ≤ 2-r-Real.sqrt (prob μ/2) := by
      unfold r
      linarith only [root_small (prob_le μ), internal_le D μ]
    apply le_sub_comm.mp
    rw [defectFactor, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm
      (stepFactor (prob μ) - keep μ s * keep μ t)]
    exact (mul_le_mul_of_nonneg_left hB hpos).trans (pair_bound μ D op hd h hc).2
  exact (step_lift μ D op hd h hb).1

theorem stable_step_mass (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (hp : 0 < prob μ)
    {x y : X} (ht : TopPair μ D x y) :
    let r := internal D μ
    let B := pairPrice r (point μ x) (point μ y)
    prob (op.uncross μ) ≤ prob μ *
      (stepFactor (prob μ) - ((2 - Real.sqrt 2)/r - 1/2) * B^2) := by
  have hk := defectFactor_lower (positive_internal μ D h hp) hp.le (prob_internal D μ h)
  exact (stable_step μ D op hd h hp ht).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_right hk (sq_nonneg _)) _)
      hp.le)

end LinearRate.RankTwo
