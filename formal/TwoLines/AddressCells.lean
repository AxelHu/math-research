import TwoLines.Lyapunov
import TwoLines.Stationary

/-!
# Half-open address cells

Inserting the next letter multiplies volume by a constant exactly,
including cells next to the endpoints of the coding interval.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory
open scoped ENNReal

variable (N : ℕ) [NeZero N]

def addressCell : ℕ → ℝ → Set ℝ
  | 0, _ => Ico (0:ℝ) 1
  | n+1, x => insertDigit (digit N x) '' addressCell n (shift N x)

theorem addressCell_subset (n : ℕ) (x : ℝ) :
    addressCell N n x ⊆ Ico (0:ℝ) 1 := by
  induction n generalizing x with
  | zero => exact Subset.rfl
  | succ n ih =>
    rintro _ ⟨y, hy, rfl⟩
    exact insertDigit_mem _ (ih _ hy)

theorem addressCell_measurable (n : ℕ) (x : ℝ) : MeasurableSet (addressCell N n x) := by
  induction n generalizing x with
  | zero => exact measurableSet_Ico
  | succ n ih => exact insertDigit_image_measurable _ (ih _)

theorem addressCell_volume (n : ℕ) (x : ℝ) :
    volume (addressCell N n x) = weight N ^ n := by
  induction n generalizing x with
  | zero => simp [addressCell, Real.volume_Ico]
  | succ n ih =>
    rw [addressCell, insertDigit_volume _ (addressCell_measurable N _ _),
      ih, pow_succ']

theorem mem_addressCell_succ (n : ℕ) {x y : ℝ} (hy : y ∈ Ico (0:ℝ) 1) :
    y ∈ addressCell N (n+1) x ↔
      digit N x = digit N y ∧ shift N y ∈ addressCell N n (shift N x) := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    have hb' := addressCell_subset N _ _ hb
    rw [digit_insertDigit _ hb', shift_insertDigit _ hb']
    exact ⟨rfl, hb⟩
  · rintro ⟨he, ht⟩
    exact ⟨shift N y, ht, by rw [he, insertDigit_digit N hy]⟩

theorem addressCell_self (n : ℕ) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    x ∈ addressCell N n x := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact (mem_addressCell_succ N n hx).mpr ⟨rfl, ih (shift_mem N hx)⟩

theorem addressCell_width (n : ℕ) {x y : ℝ} (hx : x ∈ Ico (0:ℝ) 1)
    (hy : y ∈ addressCell N n x) : dist x y ≤ (radix N)⁻¹ ^ n := by
  induction n generalizing x y with
  | zero =>
    have h₁ := addressCell_subset N _ _ hy
    rw [Real.dist_eq, pow_zero, abs_le]
    constructor <;> linarith [hx.1, hx.2, h₁.1, h₁.2]
  | succ n ih =>
    obtain ⟨b, hb, rfl⟩ := hy
    have hdist := ih (shift_mem N hx) hb
    have he : dist x (insertDigit (digit N x) b) =
        dist (shift N x) b / radix N := by
      calc
        _ = dist (insertDigit (digit N x) (shift N x)) (insertDigit (digit N x) b) :=
          congrArg (fun z => dist z (insertDigit (digit N x) b)) (insertDigit_digit N hx).symm
        _ = _ := by
          rw [Real.dist_eq, Real.dist_eq, insertDigit, insertDigit, ← sub_div,
            add_sub_add_left_eq_sub, abs_div, abs_of_pos (radix_pos N)]
    rw [he, pow_succ, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hdist (inv_nonneg.mpr (radix_pos N).le)

theorem weight_real : weight N = ENNReal.ofReal ((radix N)⁻¹) := by
  rw [weight, ENNReal.ofReal_inv_of_pos (radix_pos N), radix,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]

theorem addressCell_real (n : ℕ) (x : ℝ) :
    volume (addressCell N n x) = ENNReal.ofReal ((radix N)⁻¹ ^ n) := by
  rw [addressCell_volume, weight_real,
    ENNReal.ofReal_pow (inv_nonneg.mpr (radix_pos N).le)]

end
end TwoLines
