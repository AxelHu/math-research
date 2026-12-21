import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt

/-! The one-variable optimization for the exact period.
The objective uses the two endpoint values of the truncated quadratic
primitive of the triangular weight. -/

open Set
noncomputable section

namespace LocalPollard.PeriodicScore

/-- Integral of the triangular weight between 1-3x and 1-x. -/
def periodScore (θ x : ℝ) : ℝ :=
  4*θ*x^2 - (max (3*x+θ-1) 0)^2/2 + (max (x+θ-1) 0)^2/2

/-- Piecewise optimum for the exact period. -/
def periodValue (θ : ℝ) : ℝ :=
  if θ ≤ 3/4 then 4*θ*(1-θ)^2/(9-8*θ) else (1-θ)/4

/-- A feasible point that realizes the piecewise optimum. -/
def periodPoint (θ : ℝ) : ℝ :=
  if θ ≤ 3/4 then 3*(1-θ)/(9-8*θ) else 1/4

private def middle (θ x : ℝ) : ℝ := 4*θ*x^2 - (3*x+θ-1)^2/2
private def tail (θ x : ℝ) : ℝ := (1-θ)*(2*x-4*x^2)

variable {θ x : ℝ}

private theorem score_middle (hl : 1-θ ≤ 3*x) (hr : x ≤ 1-θ) :
    periodScore θ x = middle θ x := by
  rw [periodScore, max_eq_left (by linarith only [hl] : 0 ≤ 3*x+θ-1),
    max_eq_right (by linarith only [hr] : x+θ-1 ≤ 0)]
  unfold middle
  ring

private theorem score_tail (hx : 0 ≤ x) (hr : 1-θ ≤ x) :
    periodScore θ x = tail θ x := by
  rw [periodScore, max_eq_left (by linarith only [hr,hx] : 0 ≤ 3*x+θ-1),
    max_eq_left (by linarith only [hr] : 0 ≤ x+θ-1)]
  unfold tail
  ring

private theorem tail_le (hθ : θ ≤ 1) (x : ℝ) : tail θ x ≤ (1-θ)/4 := by
  unfold tail
  linarith only [mul_nonneg (sub_nonneg.mpr hθ) (sq_nonneg (4*x-1))]

private theorem tail_join (θ : ℝ) : tail θ (1-θ) = middle θ (1-θ) := by
  unfold tail middle
  ring

private theorem middle_le (hθ : θ ≤ 1) (hx : x ≤ 1-θ) :
    middle θ x ≤ periodValue θ := by
  have hd : 0 < 9-8*θ := by linarith only [hθ]
  unfold periodValue
  split
  · apply (le_div_iff₀ hd).mpr
    unfold middle
    linarith only [sq_nonneg ((9-8*θ)*x-3*(1-θ))]
  · rename_i h
    refine le_trans ?_ (tail_le hθ (1-θ))
    rw [tail_join]
    have hf : 0 ≤ 6*(1-θ) - (9-8*θ)*((1-θ)+x) := by
      linarith only [mul_le_mul_of_nonneg_left hx hd.le,
        mul_le_mul_of_nonneg_right (by linarith only [h] : 9-8*θ ≤ 3) (sub_nonneg.mpr hθ)]
    unfold middle
    linarith only [mul_nonneg (sub_nonneg.mpr hx) hf]

/-- Uniform upper bound for every admissible one-variable parameter. -/
theorem periodScore_le (hθ : θ ∈ Icc (0 : ℝ) 1) (hx : 0 ≤ x) :
    periodScore θ x ≤ periodValue θ := by
  rcases le_total x (1-θ) with hr|hr
  · rcases le_total (1-θ) (3*x) with hl|hl
    · rw [score_middle hl hr]
      exact middle_le hθ.2 hr
    · have hy : x ≤ (1-θ)/3 := by linarith only [hl]
      have hu : (1-θ)/3 ≤ 1-θ := by linarith only [hθ.2]
      refine le_trans ?_ (middle_le hθ.2 hu)
      rw [periodScore, max_eq_right (by linarith only [hl] : 3*x+θ-1 ≤ 0),
        max_eq_right (by linarith only [hr] : x+θ-1 ≤ 0)]
      have hs : x^2 ≤ ((1-θ)/3)^2 := pow_le_pow_left₀ hx hy 2
      unfold middle
      linarith only [mul_le_mul_of_nonneg_left hs hθ.1]
  · rw [score_tail hx hr]
    by_cases hc : θ ≤ 3/4
    · refine le_trans ?_ (middle_le hθ.2 (le_refl (1-θ)))
      rw [← tail_join]
      have hp : 0 ≤ 4*(x+(1-θ))-2 := by linarith only [hr,hc]
      unfold tail
      linarith only [mul_nonneg (sub_nonneg.mpr hθ.2)
        (mul_nonneg (sub_nonneg.mpr hr) hp)]
    · rw [periodValue, if_neg hc]
      exact tail_le hθ.2 x

private theorem middle_point (h0 : 0 ≤ θ) (hc : θ ≤ 3/4) :
    let u := 3*(1-θ)/(9-8*θ)
    u ∈ Icc (0 : ℝ) (1/3) ∧ 1-θ ≤ 3*u ∧ u ≤ 1-θ := by
  have hd : 0 < 9-8*θ := by linarith only [hc]
  have hy : 0 ≤ 1-θ := by linarith only [hc]
  dsimp only
  refine ⟨⟨div_nonneg (by linarith only [hy]) hd.le, (div_le_iff₀ hd).mpr ?_⟩, ?_,
    (div_le_iff₀ hd).mpr ?_⟩
  · linarith only [h0]
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ hd).mpr
    linarith only [mul_nonneg hy h0]
  · linarith only [mul_nonneg hy (sub_nonneg.mpr hc)]

theorem periodPoint_mem (hθ : θ ∈ Icc (0 : ℝ) 1) :
    periodPoint θ ∈ Icc (0 : ℝ) (1/3) := by
  unfold periodPoint
  split
  · rename_i hc
    exact (middle_point hθ.1 hc).1
  · norm_num [mem_Icc]

theorem periodScore_at_point (hθ : θ ∈ Icc (0 : ℝ) 1) :
    periodScore θ (periodPoint θ) = periodValue θ := by
  by_cases hc : θ ≤ 3/4
  · obtain ⟨_,hl,hr⟩ := middle_point hθ.1 hc
    rw [periodPoint, periodValue, if_pos hc, if_pos hc, score_middle hl hr]
    have hd : 0 < 9-8*θ := by linarith only [hc]
    apply (eq_div_iff hd.ne').mpr
    have h_complete (u : ℝ) :
        middle θ u * (9-8*θ) + ((9-8*θ)*u-3*(1-θ))^2/2 = 4*θ*(1-θ)^2 := by
      unfold middle
      ring
    have he := h_complete (3*(1-θ)/(9-8*θ))
    rw [mul_div_cancel₀ _ hd.ne', sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_div, add_zero] at he
    exact he
  · rw [periodPoint, periodValue, if_neg hc, if_neg hc,
      score_tail (by norm_num) (by linarith only [hc])]
    unfold tail
    ring

theorem period_isGreatest (hθ : θ ∈ Icc (0 : ℝ) 1) :
    IsGreatest (periodScore θ '' Icc (0 : ℝ) (1/3)) (periodValue θ) := by
  refine ⟨⟨periodPoint θ, periodPoint_mem hθ, periodScore_at_point hθ⟩, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact periodScore_le hθ hx.1

end LocalPollard.PeriodicScore
