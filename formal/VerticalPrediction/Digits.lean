import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Binary prefixes on real representatives

A shift discards the first k digits. Half-open cells at endpoints and
dyadic rationals use the expansion ending in zeroes.
-/

namespace VerticalPrediction

open MeasureTheory
noncomputable section

def cell (n : ℕ) (x : ℝ) : ℤ := ⌊2^n * Int.fract x⌋

def shift (n : ℕ) (x : ℝ) : ℝ := Int.fract (2^n * Int.fract x)

lemma cell_measurable (n : ℕ) : Measurable (cell n) :=
  (measurable_const.mul measurable_id.fract).floor

lemma shift_measurable (n : ℕ) : Measurable (shift n) :=
  (measurable_const.mul measurable_id.fract).fract

lemma cell_bounds (n : ℕ) (x : ℝ) : 0 ≤ cell n x ∧ cell n x < 2^n := by
  unfold cell
  constructor
  · exact Int.floor_nonneg.mpr (mul_nonneg (by positivity) (Int.fract_nonneg _))
  · rw [Int.floor_lt, Int.cast_pow, Int.cast_ofNat]
    exact mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)

lemma shift_bounds (n : ℕ) (x : ℝ) : 0 ≤ shift n x ∧ shift n x < 1 :=
  ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

@[simp] lemma shift_fract (n : ℕ) (x : ℝ) : Int.fract (shift n x) = shift n x :=
  Int.fract_fract _

lemma split_real (n : ℕ) (x : ℝ) :
    (2:ℝ)^n * Int.fract x = (cell n x : ℝ) + shift n x :=
  (Int.floor_add_fract _).symm

lemma split_scaled (k n : ℕ) (x : ℝ) :
    (2:ℝ)^(k+n) * Int.fract x =
    (((2:ℤ)^n * cell k x : ℤ) : ℝ) + 2^n * Int.fract (shift k x) := by
  rw [pow_add, mul_comm ((2:ℝ)^k), mul_assoc, split_real k, shift_fract]
  push_cast
  ring

lemma shift_shift (k n : ℕ) (x : ℝ) :
    shift n (shift k x) = shift (k+n) x := by
  change _ = Int.fract (2^(k+n) * Int.fract x)
  rw [split_scaled, Int.fract_intCast_add]
  rfl

lemma cell_split (k n : ℕ) (x : ℝ) :
    cell (k+n) x = 2^n * cell k x + cell n (shift k x) := by
  change ⌊2^(k+n) * Int.fract x⌋ = _
  rw [split_scaled, Int.floor_intCast_add]
  rfl

lemma cell_mod (k n : ℕ) (x : ℝ) :
    cell (k+n) x % (2^n) = cell n (shift k x) := by
  rw [cell_split, Int.mul_add_emod_self_left, Int.emod_eq_of_lt
    (cell_bounds n (shift k x)).1 (cell_bounds n (shift k x)).2]

lemma cell_mono {n : ℕ} {x y : ℝ} (h : cell (n+1) x = cell (n+1) y) :
    cell n x = cell n y := by
  rw [cell_split, cell_split, pow_one] at h
  have hx := cell_bounds 1 (shift n x)
  have hy := cell_bounds 1 (shift n y)
  norm_num at hx hy
  omega

lemma cell_close {n : ℕ} {x y : ℝ} (h : cell n x = cell n y) :
    |Int.fract x - Int.fract y| ≤ 1 / 2^n := by
  have hx := split_real n x
  have hy := split_real n y
  rw [h] at hx
  have h1 := shift_bounds n x
  have h2 := shift_bounds n y
  rw [le_div_iff₀ (by positivity), mul_comm, ← abs_of_pos
    (show (0:ℝ) < 2^n by positivity), ← abs_mul, abs_le]
  constructor <;> linarith

variable {μ : Measure ℝ}

lemma shift_preserving (h : MeasurePreserving (shift 1) μ μ) (n : ℕ) :
    MeasurePreserving (shift n) μ μ := by
  have ha : MeasurePreserving (shift 0) μ μ := by
    have he : shift 0 ∘ shift 1 = shift 1 := by funext x; exact shift_shift 1 0 x
    have hh : Measure.map (shift 0) μ = μ := by
      calc
        _ = Measure.map (shift 0) (Measure.map (shift 1) μ) := by rw [h.map_eq]
        _ = μ := by rw [Measure.map_map (shift_measurable _) h.measurable, he, h.map_eq]
    exact ⟨shift_measurable _,hh⟩
  induction n with
  | zero => exact ha
  | succ n ih =>
    have he : shift 1 ∘ shift n = shift (n+1) := by funext x; exact shift_shift n 1 x
    rw [← he]
    exact h.comp ih

end
end VerticalPrediction
