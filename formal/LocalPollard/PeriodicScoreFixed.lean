import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt

/-! A fixed interior triple for shortened periods. All quantities here
belong to the finite-dimensional two-layer problem. -/

open Set
noncomputable section

namespace LocalPollard.PeriodicScore

/-- Unfolded form of the clipped quadratic optimum. This definition agrees
by reduction with sharpCost, without importing the interval machinery. -/
def arcCost (p q a : ℝ) : ℝ :=
  let z := max 0 (min (min p q) (min a ((p+q+a-1)/2)))
  z*(p+q+a-1-z)

theorem arcCost_vertex {p q a z : ℝ} (hz : p+q+a-1 = 2*z)
    (h0 : 0 ≤ z) (hp : z ≤ p) (hq : z ≤ q) (ha : z ≤ a) :
    arcCost p q a = z^2 := by
  unfold arcCost
  rw [show (p+q+a-1)/2 = z by linarith only [hz], min_eq_right ha,
    min_eq_right (le_min hp hq), max_eq_right h0]
  dsimp only
  rw [hz]
  ring

def fixedB (h : ℝ) : ℝ := 5/8-9*h/64
def fixedA (h : ℝ) : ℝ := 1/4+3*h/32

/-- The compressed two-layer weighted sum, after factoring out the full
period weight. The incomplete phase interval has length 3/8. -/
def fixedCost (h : ℝ) : ℝ :=
  (arcCost (fixedB h) (fixedB h) (fixedA h) +
     2*h*arcCost (3/8) (fixedB h) (fixedA h) +
     h^2*arcCost (3/8) (3/8) (fixedA h))/(1+3*h/8)^2

def fixedQuartic (h : ℝ) : ℝ :=
  h/16+3*h^2/256-9*h^3/8192-9*h^4/4096

variable {h : ℝ}

theorem fixed_admissible (hh : h ∈ Icc (0 : ℝ) 1) :
    fixedB h ∈ Icc (3/8 : ℝ) 1 ∧ fixedA h ∈ Icc (0 : ℝ) (1-3*h/8) := by
  unfold fixedB fixedA
  exact ⟨⟨by linarith [hh.2], by linarith [hh.1]⟩,
    ⟨by linarith [hh.1], by linarith [hh.2]⟩⟩

theorem fixed_masses (hh : 0 ≤ h) :
    (fixedB h+h*(3/8))/(1+3*h/8) = 5/8 ∧ fixedA h/(1+3*h/8) = 1/4 := by
  have hd : 0 < 1+3*h/8 := by positivity
  unfold fixedB fixedA
  constructor <;> apply (div_eq_iff hd.ne').mpr <;> ring

theorem fixed_target : arcCost (5/8) (5/8) (1/4) = 1/16 := by
  norm_num [arcCost, min_def, max_def]

theorem fixed_full (hh : h ∈ Icc (0 : ℝ) 1) :
    arcCost (fixedB h) (fixedB h) (fixedA h) = (1/4-3*h/32)^2 := by
  unfold fixedB fixedA
  apply arcCost_vertex <;> linarith only [hh.1,hh.2]

theorem fixed_mixed (hh : h ∈ Icc (0 : ℝ) 1) :
    arcCost (3/8) (fixedB h) (fixedA h) = (1/8-3*h/128)^2 := by
  unfold fixedB fixedA
  apply arcCost_vertex <;> linarith only [hh.1,hh.2]

theorem fixed_corner (hh : h ∈ Icc (0 : ℝ) 1) :
    arcCost (3/8) (3/8) (fixedA h) = (3*h/64)^2 := by
  unfold fixedA
  apply arcCost_vertex <;> linarith only [hh.1,hh.2]

theorem fixed_gap (hh : h ∈ Icc (0 : ℝ) 1) :
    arcCost (5/8) (5/8) (1/4) - fixedCost h = fixedQuartic h/(1+3*h/8)^2 := by
  have hd : 0 < 1+3*h/8 := by linarith only [hh.1]
  rw [fixed_target, fixedCost, fixed_full hh, fixed_mixed hh, fixed_corner hh]
  apply (eq_div_iff (pow_ne_zero 2 hd.ne')).mpr
  rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hd.ne')]
  unfold fixedQuartic
  ring

/-- Uniform lower certificate with equality at h = 1. -/
theorem fixed_lower_identity (h : ℝ) :
    fixedQuartic h - (581/15488)*h*(1+3*h/8)^2 =
      9*h*(1-h)*(121*h^2+472*h+1376)/495616 := by
  unfold fixedQuartic
  ring

theorem fixed_upper_identity (h : ℝ) :
    h/16*(1+3*h/8)^2 - fixedQuartic h =
      9*h^2*(2*h^2+9*h+32)/8192 := by
  unfold fixedQuartic
  ring

theorem fixedQuartic_lower (hh : h ∈ Icc (0 : ℝ) 1) :
    (581/15488)*h*(1+3*h/8)^2 ≤ fixedQuartic h := by
  apply sub_nonneg.mp
  rw [fixed_lower_identity]
  have h0 := hh.1
  have h1 := sub_nonneg.mpr hh.2
  positivity

theorem fixedQuartic_pos (h0 : 0 < h) (h1 : h ≤ 1) : 0 < fixedQuartic h :=
  lt_of_lt_of_le (by positivity) (fixedQuartic_lower ⟨h0.le,h1⟩)

theorem fixed_gap_bounds (hh : h ∈ Icc (0 : ℝ) 1) :
    (581/15488)*h ≤ arcCost (5/8) (5/8) (1/4) - fixedCost h ∧
    arcCost (5/8) (5/8) (1/4) - fixedCost h ≤ h/16 := by
  have h0 := hh.1
  have hd : 0 < (1+3*h/8)^2 := by positivity
  rw [fixed_gap hh, le_div_iff₀ hd, div_le_iff₀ hd]
  refine ⟨fixedQuartic_lower hh, sub_nonneg.mp ?_⟩
  rw [fixed_upper_identity]
  positivity

theorem fixed_gap_pos (h0 : 0 < h) (h1 : h ≤ 1) :
    fixedCost h < arcCost (5/8) (5/8) (1/4) := by
  have h := (fixed_gap_bounds ⟨h0.le,h1⟩).1
  linarith only [h,h0]

theorem fixed_gap_at_one : arcCost (5/8) (5/8) (1/4) - fixedCost 1 = 581/15488 := by
  rw [fixed_gap (by norm_num [mem_Icc] : (1 : ℝ) ∈ Icc 0 1)]
  norm_num [fixedQuartic]

end LocalPollard.PeriodicScore
