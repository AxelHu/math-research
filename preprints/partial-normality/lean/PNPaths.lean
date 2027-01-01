import PNRounded

/-! # Weight of a tree of possible digit histories -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

namespace Noise

def offset (b j : ℕ) : ℤ := (j:ℤ) - (b+1:ℤ)

theorem step_index (b : ℕ) (z : ℝ) :
    ∃ j ∈ range (2*b+3), offset b j = center (b*z) - (b:ℤ)*center z := by
  have h := abs_le.mp (rem_bound b z)
  let d := center (b*z) - (b:ℤ)*center z
  have low : -((b:ℤ)+1) ≤ d := h.1
  have high : d ≤ (b:ℤ)+1 := h.2
  refine ⟨(d+((b:ℤ)+1)).toNat,mem_range.mpr (by omega),?_⟩
  change offset b _ = d
  unfold offset
  omega

variable {b : ℕ} (D : Noise b)

def growth (p : ℕ) : ℝ := 1+(2*b+2)*D.q^p

theorem weight_sum (p : ℕ) :
    ∑ j ∈ range (2*b+3), D.weight p (offset b j) = D.growth p := by
  have id (j : ℕ) : D.weight p (offset b j) =
      (if j = b+1 then 1-D.q^p else 0) + D.q^p := by
    have iff : offset b j = 0 ↔ j = b+1 := by
      unfold offset
      omega
    simp only [weight,iff]
    split <;> ring
  simp_rw [id]
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_range.mpr (by omega)),
    sum_const,card_range,nsmul_eq_mul,growth]
  push_cast
  ring

def score (p n : ℕ) (x : ℝ) : ℝ := (D.test n x * D.test (n+1) x)^p

theorem score_nonneg (p n : ℕ) (x : ℝ) : 0 ≤ D.score p n x :=
  pow_nonneg (mul_nonneg (D.test_nonneg _ _) (D.test_nonneg _ _)) _

theorem score_zero (p : ℕ) (x : ℝ) : D.score p 0 x ≤ 1 := by
  have h := D.test_mono x (Nat.zero_le 1)
  rw [score,D.test_zero,one_mul]
  change D.test 1 x ≤ D.test 0 x at h
  rw [D.test_zero] at h
  exact pow_le_one₀ (D.test_nonneg _ _) h

theorem score_step (hb : 1 < b) (p n : ℕ) (x : ℝ) :
    D.score p (n+1) x ≤ D.score p n x *
      D.weight p (center ((b:ℝ)^(n+1)*x)-(b:ℤ)*center ((b:ℝ)^n*x)) := by
  let z := (b:ℝ)^n*x
  have id : D.score p (n+1) x =
      D.score p n x * (D.phi z * D.phi (b*z))^p := by
    unfold score
    rw [← mul_pow, D.test_step (n+1), D.test_step n, pow_succ' (b:ℝ) n, mul_assoc (b:ℝ)]
    dsimp [z]
    ring
  rw [id,pow_succ' (b:ℝ) n,mul_assoc (b:ℝ)]
  exact mul_le_mul_of_nonneg_left (D.paired hb p z) (D.score_nonneg p n x)

end Noise

end Normality
