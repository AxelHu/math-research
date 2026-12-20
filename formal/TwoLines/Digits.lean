import TwoLines.Defs
import Mathlib.MeasureTheory.Function.Floor

/-!
# A half-open interval model of the full shift

The half-open choice fixes an address at every endpoint. The alphabet
may be enumerated in any order.
-/

namespace TwoLines

noncomputable section

open Set

def radix (N : ℕ) : ℝ := 2 * (N : ℝ)

def enumerate (N : ℕ) : Letter N ≃ Fin (2 * N) :=
  Fintype.equivFinOfCardEq (by simp [Letter])

def shift (N : ℕ) (x : ℝ) := radix N * x - (⌊radix N * x⌋₊ : ℝ)

theorem shift_measurable (N : ℕ) : Measurable (shift N) := by
  have hm : Measurable (fun x : ℝ => radix N * x) := measurable_const.mul measurable_id
  exact hm.sub ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hm.nat_floor)

theorem radix_ge_two (N : ℕ) [NeZero N] : 2 ≤ radix N := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
  unfold radix
  linarith

theorem radix_pos (N : ℕ) [NeZero N] : 0 < radix N := by
  linarith [radix_ge_two N]

theorem digit_count_pos (N : ℕ) [NeZero N] : 0 < 2 * N :=
  Nat.mul_pos (by decide) (NeZero.pos N)

def digit (N : ℕ) [NeZero N] (x : ℝ) : Letter N :=
  (enumerate N).symm ⟨⌊radix N * x⌋₊ % (2 * N), Nat.mod_lt _ (digit_count_pos N)⟩

theorem digit_measurable (N : ℕ) [NeZero N] : Measurable (digit N) :=
  (measurable_of_countable (fun n : ℕ =>
    (enumerate N).symm ⟨n % (2 * N), Nat.mod_lt _ (digit_count_pos N)⟩)).comp
      ((measurable_const (a := radix N)).mul measurable_id).nat_floor

variable {N : ℕ}

def insertDigit (i : Letter N) (x : ℝ) := ((enumerate N i).val + x) / radix N

theorem insertDigit_continuous (i : Letter N) : Continuous (insertDigit i) :=
  (continuous_const.add continuous_id).div_const _

variable [NeZero N]

theorem insertDigit_mem (i : Letter N) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    insertDigit i x ∈ Ico (0 : ℝ) 1 := by
  have hi : ((enumerate N i).val : ℝ) + 1 ≤ radix N := by
    unfold radix
    exact_mod_cast Nat.succ_le_of_lt (enumerate N i).isLt
  refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hx.1) (radix_pos _).le, ?_⟩
  rw [insertDigit, div_lt_iff₀ (radix_pos N)]
  linarith [hx.2]

theorem shift_mem (N : ℕ) [NeZero N] {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    shift N x ∈ Ico (0 : ℝ) 1 := by
  refine ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg (radix_pos N).le hx.1)), ?_⟩
  unfold shift
  linarith [Nat.lt_floor_add_one (radix N * x)]

theorem digit_val (N : ℕ) [NeZero N] {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (enumerate N (digit N x)).val = ⌊radix N * x⌋₊ := by
  have hlt : ⌊radix N * x⌋₊ < 2 * N := by
    rw [Nat.floor_lt (mul_nonneg (radix_pos N).le hx.1)]
    push_cast
    exact (mul_lt_mul_of_pos_left hx.2 (radix_pos N)).trans_eq (mul_one _)
  simp [digit, Nat.mod_eq_of_lt hlt]

theorem insertDigit_digit (N : ℕ) [NeZero N] {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    insertDigit (digit N x) (shift N x) = x := by
  rw [insertDigit, digit_val N hx, shift, add_sub_cancel, mul_div_cancel_left₀ _ (radix_pos N).ne']

theorem floor_insertDigit (i : Letter N) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ⌊radix N * insertDigit i x⌋₊ = (enumerate N i).val := by
  rw [insertDigit, mul_div_cancel₀ _ (radix_pos _).ne']
  rw [Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) hx.1)]
  exact ⟨le_add_of_nonneg_right hx.1, add_lt_add_right hx.2 _⟩

theorem digit_insertDigit (i : Letter N) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    digit N (insertDigit i x) = i := by
  apply (enumerate N).injective
  exact Fin.ext ((digit_val N (insertDigit_mem i hx)).trans (floor_insertDigit i hx))

theorem shift_insertDigit (i : Letter N) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    shift N (insertDigit i x) = x := by
  rw [shift, floor_insertDigit i hx, insertDigit, mul_div_cancel₀ _ (radix_pos _).ne',
      add_sub_cancel_left]

theorem dist_same_digit {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1)
    (he : digit N x = digit N y) : dist x y = dist (shift N x) (shift N y) / radix N := by
  have hf : ⌊radix N * x⌋₊ = ⌊radix N * y⌋₊ := by
    rw [← digit_val N hx, ← digit_val N hy, he]
  rw [Real.dist_eq, Real.dist_eq, shift, shift, hf, sub_sub_sub_cancel_right,
      ← mul_sub, abs_mul, abs_of_pos (radix_pos _), mul_div_cancel_left₀ _ (radix_pos _).ne']

end
end TwoLines
