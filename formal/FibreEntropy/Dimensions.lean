import FibreEntropy.Area
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp

/-!
# Integer dimensions of the record

We use the same length at the short end of each rectangle, padded to the
maximum allowed width. The actual union in the paper is a subset.
-/

namespace FibreEntropy
noncomputable section
open Real

def iterations (A W : ℝ) : ℕ := ⌈100 * W / A⌉₊
def width (A W : ℝ) : ℕ := 5 * iterations A W + 6
def axisLength (T R : ℝ) : ℕ := ⌈10000000 * (T+R)⌉₊
def depth (T R : ℝ) : ℕ := axisLength T R + 5000 * ⌈T⌉₊ + 6

variable {A W T R : ℝ}

theorem width_mono (hA : 0 < A) : Monotone (width A) := by
  intro u v huv
  have h : iterations A u ≤ iterations A v :=
    Nat.ceil_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left huv (by norm_num)) hA.le)
  unfold width
  omega

theorem depth_mono (T : ℝ) : Monotone (depth T) := by
  intro u v huv
  have h : axisLength T u ≤ axisLength T v :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left (by linarith : T+u ≤ T+v) (by norm_num))
  unfold depth
  omega

theorem width_bound (hA : 0 < A) (hW : 0 ≤ W) :
    (width A W : ℝ) ≤ 500/A * W + 11 := by
  have h : (iterations A W : ℝ) < 100*W/A+1 :=
    Nat.ceil_lt_add_one (by positivity)
  unfold width
  push_cast
  rw [div_eq_mul_inv] at h ⊢
  linarith

theorem depth_bound (hT : 1 ≤ T) (hR : 0 ≤ R) :
    (depth T R : ℝ) ≤ 10010007*T + 10000000*R := by
  have hT₀ : 0 ≤ T := by linarith
  have h : (axisLength T R : ℝ) < 10000000*(T+R)+1 :=
    Nat.ceil_lt_add_one (by positivity)
  have ht := Nat.ceil_lt_add_one hT₀
  unfold depth
  push_cast
  linarith

theorem width_small (hA : 0 < A) (hT : 1 ≤ T) (hW : W ≤ 8*A*T) :
    (width A W : ℝ) ≤ 4011*T := by
  have h := width_mono hA hW
  have ht : 0 ≤ T := by linarith
  have h₀ := width_bound hA (show 0 ≤ 8*A*T by positivity)
  have he : 500/A * (8*A*T) = 4000*T := by field_simp; ring
  rw [he] at h₀
  exact (Nat.cast_le.mpr h).trans (by linarith)

theorem width_fits (hA : 0 < A) (hT : 1 ≤ T) (hW : W ≤ 8*A*T) (R : ℝ) :
    axisLength T R + width A W ≤ depth T R := by
  have h₁ := width_small hA hT hW
  have ht := Nat.le_ceil T
  have h₂ : (width A W : ℝ) ≤ 5000*(⌈T⌉₊ : ℝ) := by linarith
  have h₃ : width A W ≤ 5000*⌈T⌉₊ := by exact_mod_cast h₂
  unfold depth
  omega

theorem depth_small (hT : 1 ≤ T) (hR : R ≤ 2*T^2) :
    (depth T R : ℝ) ≤ 31000000*T^2 := by
  refine (Nat.cast_le.mpr (depth_mono T hR)).trans ?_
  refine (depth_bound hT (by positivity)).trans ?_
  nlinarith

theorem concrete_area {D : ℝ} (hA : 0 < A) (hT : 1 ≤ T)
    (hW : W ≤ 8*A*T) (hD : D ≤ A*T^2) :
    500/A * (10010007*T*W + 10000000*D) + 11*(31000000*T^2) ≤
      50000000000*T^2 := by
  have h₀ : 0 ≤ 10010007*T := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hW h₀
  have h₂ : 10010007*T*W + 10000000*D ≤ 90080056 * A*T^2 := by
    nlinarith
  have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 500/A)
  have he : 500/A * (90080056*A*T^2) = 45040028000*T^2 := by field_simp; ring
  rw [he] at h₃
  nlinarith

end
end FibreEntropy
