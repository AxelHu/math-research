import RankTwoDynamics.StepEquality

/-! Sharpness and the complete equality statement for linear tail stability. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

theorem root_two_gap : 0 < Real.sqrt 2 - 1 := by
  apply sub_pos.mpr
  simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2)

theorem strict_linear_tail {r p T d : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) (ht₀ : 0 ≤ T) (ht : T ≤ r)
    (hd : 0 < d) (hu : p < r^2) (hb : T^2 + r*d ≤ 2*p) :
    (Real.sqrt 2 - 1) * d < Real.sqrt (2*p) - T := by
  have hs := Real.sqrt_lt_sqrt (show 0 ≤ 2*p by positivity)
    (show 2*p < 2*r^2 by linarith only [hu])
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2) (r^2), Real.sqrt_sq hr] at hs
  have hk : (Real.sqrt (2*p)+T)*((Real.sqrt 2-1)*d) < r*d := by
    refine (mul_lt_mul_of_pos_right (add_lt_add_of_lt_of_le hs ht)
      (mul_pos root_two_gap hd)).trans_eq ?_
    have he : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linarith only [congrArg (fun u => u*r*d) he]
  have hv : (Real.sqrt (2*p)+T)*((Real.sqrt 2-1)*d) <
      (Real.sqrt (2*p)+T)*(Real.sqrt (2*p)-T) := by
    linarith only [hb, hk, Real.sq_sqrt (show 0 ≤ 2*p by positivity)]
  exact lt_of_mul_lt_mul_left hv (add_nonneg (Real.sqrt_nonneg _) ht₀)

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)
  {x y : X}

theorem stable_linear_equal_zero (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (ht : TopPair μ D x y) :
    (Real.sqrt 2-1) * chainOrPair (internal D μ) (point μ x) (point μ y) =
      Real.sqrt (2 * prob μ) - op.remaining μ 0 ↔
      prob μ = 0 ∨ twins D μ ∨ Diffuse μ D := by
  have hd' : 0 ≤ chainOrPair (internal D μ) (point μ x) (point μ y) :=
    le_min (sub_nonneg.mpr (point_le μ D ht.first)) (pairPrice_nonneg _ _ _)
  have hw : op.remaining μ 0 = Real.sqrt (2 * prob μ) ↔ prob μ = 0 ∨ twins D μ :=
    tail_equality op μ D hd h 0
  constructor
  · intro he
    by_cases hx : Diffuse μ D
    · exact Or.inr (Or.inr hx)
    rcases hd'.eq_or_lt with hz | hu
    · rw [← hz, mul_zero] at he
      exact Or.imp id Or.inl (hw.mp (by linarith only [he]))
    exact ((strict_linear_tail (internal_nonneg D μ) (prob_nonneg μ)
      (op.remaining_nonneg μ 0) (tail_internal op μ D hd h 0) hu (less_than_diffuse μ D op hd h ht hx)
      (stable_tail op μ D hd h 0 ht).1).ne he).elim
  rw [← or_assoc, ← hw]
  rintro (he | hx)
  · refine le_antisymm (stable_tail op μ D hd h 0 ht).2 ?_
    rw [he, sub_self]
    exact mul_nonneg root_two_gap.le hd'
  rw [diffuse_tail μ D op hd h hx 0, op.iterate_zero, diffuse_prob _ D op hd h hx,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_sq (internal_nonneg D μ),
    chainOrPair, diffuse_price μ D ht hx, hx _ ht.first, sub_zero, min_self]
  ring

theorem stable_linear_equal (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (n : ℕ)
    (ht : TopPair (op.iterate μ n) D x y) :
    let ξ := op.iterate μ n
    (Real.sqrt 2-1) * chainOrPair (internal D ξ) (point ξ x) (point ξ y) =
      Real.sqrt (2 * op.crossingProbability μ n) - op.remaining μ n ↔
      prob ξ = 0 ∨ twins D ξ ∨ Diffuse ξ D := by
  rw [← remaining_rebase μ op n]
  exact stable_linear_equal_zero _ D op hd h ht

end LinearRate.RankTwo
