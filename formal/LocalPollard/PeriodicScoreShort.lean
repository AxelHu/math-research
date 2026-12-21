import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt

/-! The short-period score, including the cost of the extra phase interval
in each sliding window. -/

open Set
noncomputable section

namespace LocalPollard.PeriodicScore

/-- The short-period one-variable objective before choosing a quadratic piece. -/
def shortScore (θ z : ℝ) : ℝ :=
  let s := (1-3*z)/2
  let v := (1+z)/2
  θ*z - ((max (θ-s) 0)^2 - (max (-θ-s) 0)^2 - (max (θ-v) 0)^2)/2

def shortValue (θ : ℝ) : ℝ :=
  if θ ≤ 3/5 then θ/3-4*θ^2/9 else (1-θ)^2/4

def shortPoint (θ : ℝ) : ℝ :=
  if θ ≤ 3/5 then (3-2*θ)/9 else (1-θ)/2

variable {θ z : ℝ}

private theorem score_outer (h : (1+z)/2 ≤ θ) (hz : z ∈ Icc (0 : ℝ) 1) :
    shortScore θ z = z*(1-z-θ) := by
  unfold shortScore
  dsimp only
  rw [max_eq_left (by linarith only [h,hz.1] : 0 ≤ θ-(1-3*z)/2),
    max_eq_right (by linarith only [h,hz.2] : -θ-(1-3*z)/2 ≤ 0),
    max_eq_left (sub_nonneg.mpr h)]
  ring

private theorem score_inner (h : θ ≤ (1+z)/2) (hl : (1-3*z)/2 ≤ θ)
    (hr : -θ ≤ (1-3*z)/2) :
    shortScore θ z = θ*z - (θ-(1-3*z)/2)^2/2 := by
  unfold shortScore
  dsimp only
  rw [max_eq_left (sub_nonneg.mpr hl), max_eq_right (sub_nonpos.mpr hr),
    max_eq_right (sub_nonpos.mpr h)]
  ring

private theorem inner_vertex_bound (θ z : ℝ) :
    θ*z - (θ-(1-3*z)/2)^2/2 ≤ θ/3-4*θ^2/9 := by
  linarith only [sq_nonneg (9*z+2*θ-3)]

/-- The two linear tails are also dominated by the inner vertex. -/
private theorem inner_bound (hθ : 0 ≤ θ) (h : θ ≤ (1+z)/2) :
    shortScore θ z ≤ θ/3-4*θ^2/9 := by
  rcases le_total θ ((1-3*z)/2) with hl|hl
  · unfold shortScore
    dsimp only
    rw [max_eq_right (sub_nonpos.mpr hl),
      max_eq_right (by linarith only [hθ,hl] : -θ-(1-3*z)/2 ≤ 0),
      max_eq_right (sub_nonpos.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left hl hθ, sq_nonneg θ]
  rcases le_total (-θ) ((1-3*z)/2) with hr|hr
  · rw [score_inner h hl hr]
    exact inner_vertex_bound θ z
  · unfold shortScore
    dsimp only
    rw [max_eq_left (sub_nonneg.mpr hl), max_eq_left (sub_nonneg.mpr hr),
      max_eq_right (sub_nonpos.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left hr hθ, sq_nonneg θ]

theorem shortScore_le (hθ : θ ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    shortScore θ z ≤ shortValue θ := by
  unfold shortValue
  rcases le_total θ ((1+z)/2) with h|h
  · refine (inner_bound hθ.1 h).trans ?_
    split
    · exact le_rfl
    · linarith only [sq_nonneg (5*θ-3)]
  rw [score_outer h hz]
  split
  · rename_i hc
    have hf : 0 ≤ 1-θ-z-(2*θ-1) := by linarith only [h,hc]
    have hz' : 0 ≤ 2*θ-1-z := by linarith only [h]
    linarith only [mul_nonneg hz' hf, inner_vertex_bound θ (2*θ-1)]
  · linarith only [sq_nonneg (2*z-(1-θ))]

/-- The optimizer always stays in the unsaturated window regime at scale h ≤ 1. -/
theorem shortPoint_feasible (hθ : θ ∈ Icc (0 : ℝ) 1) :
    shortPoint θ ∈ Icc (0 : ℝ) (1/3) ∧ shortPoint θ + θ ≤ 1 := by
  unfold shortPoint
  split <;> rename_i hc <;> exact ⟨⟨by linarith [hθ.1,hθ.2], by linarith [hθ.1,hθ.2]⟩,
    by linarith [hθ.1,hθ.2]⟩

theorem shortPoint_mem (hθ : θ ∈ Icc (0 : ℝ) 1) :
    shortPoint θ ∈ Icc (0 : ℝ) 1 :=
  ⟨(shortPoint_feasible hθ).1.1, (shortPoint_feasible hθ).1.2.trans (by norm_num)⟩

theorem shortScore_at_point (hθ : θ ∈ Icc (0 : ℝ) 1) :
    shortScore θ (shortPoint θ) = shortValue θ := by
  have hz := shortPoint_mem hθ
  by_cases hc : θ ≤ 3/5
  · rw [shortPoint, shortValue, if_pos hc, if_pos hc,
      score_inner (by linarith only [hc]) (by linarith only [hθ.1])
        (by linarith only [hθ.1])]
    ring
  · rw [shortPoint, if_neg hc] at hz
    rw [shortPoint, shortValue, if_neg hc, if_neg hc,
      score_outer (by linarith only [hc]) hz]
    ring

theorem short_isGreatest (hθ : θ ∈ Icc (0 : ℝ) 1) :
    IsGreatest (shortScore θ '' Icc (0 : ℝ) 1) (shortValue θ) := by
  refine ⟨⟨shortPoint θ, shortPoint_mem hθ, shortScore_at_point hθ⟩, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact shortScore_le hθ hz

end LocalPollard.PeriodicScore
