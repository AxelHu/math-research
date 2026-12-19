import PeakCoeff.Digits.LockConstants
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! Constants and coordinates used for the sharp phase endpoint. -/

noncomputable section
namespace PeakWindow
open PeakDigits Real Set

def left (s : ℕ) := contact s - 2*edge s
def middle (s : ℕ) := contact s - edge s
def arc (s : ℕ) := Icc (left s) (contact s)
def rate (s : ℕ) := 1/((s:ℝ)-1)
def pull (s : ℕ) (y : ℝ) := (y-π)/(s:ℝ)
def raise (s : ℕ) (y : ℝ) := (y+π)/(s:ℝ)

variable {s : ℕ} (hs : 3≤s)
include hs

theorem large : (1:ℝ)<s := by linarith [real_base hs]
theorem positive : (0:ℝ)<s := by linarith [large hs]

theorem rate_pos : 0<rate s := one_div_pos.mpr (sub_pos.mpr (large hs))
theorem rate_mul : rate s*((s:ℝ)-1)=1 := div_mul_cancel₀ _ (by linarith [large hs])

theorem edge_eq : edge s*s=π := div_mul_cancel₀ _ (positive hs).ne'
theorem edge_pos : 0<edge s := div_pos pi_pos (positive hs)
theorem edge_third : edge s≤π/3 :=
  div_le_div_of_nonneg_left pi_pos.le (by norm_num) (real_base hs)

theorem left_lt : left s < -contact s := by
  unfold left
  linarith [contact_lt_edge hs]

theorem left_bound : -π<left s := by
  unfold left
  linarith [contact_pos s,edge_third hs,pi_pos]

theorem middle_neg : middle s<0 := sub_neg.mpr (contact_lt_edge hs)

theorem middle_eq : middle s * (s:ℝ) = -contact s := by
  unfold middle
  linarith only [contact_eq s,edge_eq hs]

theorem middle_range : -(π/4)<middle s := by
  apply lt_of_mul_lt_mul_right _ (positive hs).le
  rw [middle_eq hs]
  nlinarith [real_base hs,contact_le hs,pi_pos]

theorem pull_left : pull s (-contact s)=left s := by
  rw [pull,div_eq_iff (positive hs).ne',left]
  linarith only [contact_eq s,edge_eq hs]

theorem pull_right : pull s (contact s) = -contact s := by
  rw [pull,div_eq_iff (positive hs).ne']
  linarith only [contact_eq s]

theorem raise_left : raise s (-contact s)=contact s := by
  rw [raise,div_eq_iff (positive hs).ne']
  linarith only [contact_eq s]

theorem pull_range {y : ℝ} (hy : y ∈ Icc (-contact s) (contact s)) :
    pull s y ∈ Icc (left s) (-contact s) := by
  constructor
  · rw [←pull_left hs]
    exact div_le_div_of_nonneg_right (sub_le_sub hy.1 le_rfl) (positive hs).le
  · rw [←pull_right hs]
    exact div_le_div_of_nonneg_right (sub_le_sub hy.2 le_rfl) (positive hs).le

theorem raise_range {y : ℝ} (hy : y∈Icc (left s) (-contact s)) :
    raise s y ∈ Icc (-contact s) (contact s) := by
  have hp : 0<raise s y := div_pos (by linarith [left_bound hs,hy.1]) (positive hs)
  have he : raise s y≤raise s (-contact s) := by
    unfold raise
    gcongr
    exact hy.2
  rw [raise_left hs] at he
  exact ⟨(neg_nonpos.mpr (contact_pos s).le).trans hp.le,he⟩

end PeakWindow
