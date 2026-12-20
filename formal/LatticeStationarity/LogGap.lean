import LatticeStationarity.Product
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! The quotient of natural logarithms agrees with the coefficient
in any other base when multiplied by the logarithm of the length. -/

noncomputable section

namespace LatticeStationarity

open NumberField

variable {K : Type*} [Field K] {β : K}

/-- The gap bound depends on the length of the first interval.
The number of later digits is unrestricted. -/
def GapProperty (β : K) (cost : ℝ → ℕ → ℝ) : Prop :=
  ∀ S : Finset K, ∃ A : ℝ, 0 < A ∧ ∀ (n g : ℕ) (z : K),
    cost A n < (g : ℝ) → Cancellation S β n g z → z = 0

def logarithmic (n : ℕ) : ℝ := 1 + Real.log (n+1)

theorem logarithmic_one (n : ℕ) : 1 ≤ logarithmic n :=
  le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))

theorem simplify_cost {b : ℝ} (hb : 0 ≤ b)
    (h : GapProperty β (fun A n => A + b * Real.log (n+1))) :
    GapProperty β (fun A n => A * logarithmic n) := by
  intro S
  obtain ⟨A,hA,he⟩ := h S
  refine ⟨A+b, by positivity, ?_⟩
  intro n g z hg
  apply he
  have hl : 0 ≤ Real.log ((n : ℝ)+1) :=
    Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  unfold logarithmic at hg
  nlinarith [mul_nonneg hA.le hl]

variable [NumberField K]

def coefficient (β : K) : ℝ := (neutralDegree β : ℝ) / (-Real.log (contraction β))

theorem log_pos (hb : β ≠ 0) (w : InfinitePlace K) (hw : w β < 1) :
    0 < -Real.log (contraction β) :=
  neg_pos.mpr (Real.log_neg (contraction_pos hb) (contraction_lt hb w hw))

theorem coefficient_nonneg (hb : β ≠ 0) (w : InfinitePlace K) (hw : w β < 1) :
    0 ≤ coefficient β := div_nonneg (Nat.cast_nonneg _) (log_pos hb w hw).le

theorem sharp_gap (hb : β ≠ 0) (w : InfinitePlace K) (hw : w β < 1) :
    GapProperty β (fun A n => A + coefficient β * Real.log (n+1)) := by
  intro S
  obtain ⟨C,hc,hh⟩ := obstruction S hb
  have hC := zero_lt_one.trans_le hc
  have hr := contraction_pos hb
  have ht := log_pos hb w hw
  have hu := Real.log_nonneg hc
  refine ⟨(Real.log C + 1) / (-Real.log (contraction β)), by positivity, ?_⟩
  intro n g z hg h
  by_contra hz
  have hl := Real.log_nonneg (hh n g z h hz)
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hC.ne',Real.log_pow,Real.log_pow] at hl
  dsimp only at hg
  rw [coefficient,div_mul_eq_mul_div,← add_div,div_lt_iff₀ ht] at hg
  linarith

theorem separated (hb : β ≠ 0) (w : InfinitePlace K) (hw : w β < 1) :
    GapProperty β (fun A n => A * logarithmic n) :=
  simplify_cost (coefficient_nonneg hb w hw) (sharp_gap hb w hw)

end LatticeStationarity
