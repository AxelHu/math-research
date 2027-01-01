import PNCompact
import Mathlib.Data.Nat.Log

/-! # Arithmetic separation of normalized leading digits -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

/-- A positive rational ratio of two mantissas with integer numerator
and denominator cannot be too close to one. -/
theorem integral_gap {x y t : ℝ} {a q : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (ne : a ≠ q)
    (h : (q:ℝ)*y = (a:ℝ)*x) (ht : (a:ℝ)*x ≤ t) :
    1 ≤ t * |y-x| := by
  have hdiff : 1 ≤ |(a:ℝ) - q| := by
    rcases lt_or_gt_of_ne ne with h' | h'
    · have h'' : (a:ℝ)+1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt h'
      linarith [neg_le_abs ((a:ℝ)-q)]
    · have h'' : (q:ℝ)+1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt h'
      linarith [le_abs_self ((a:ℝ)-q)]
  have hprod : (q:ℝ) * (y-x) = ((a:ℝ)-q)*x := by linarith
  have habs := congrArg abs hprod
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg q),
    abs_of_nonneg (show 0 ≤ x by linarith)] at habs
  have qt : (q:ℝ) ≤ t := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
  exact le_trans (show 1 ≤ (q:ℝ)*|y-x| by
      rw [habs]
      nlinarith)
    (mul_le_mul_of_nonneg_right qt (abs_nonneg _))

structure Pair where
  b : ℕ
  c : ℕ
  h : ℕ
  hb : 1 < b
  hc : 1 < c
  hh : 0 < h
  independent : ∀ d : ℕ, 0 < d → ∀ a : ℕ, c^d ≠ b^a

namespace Pair

variable (p : Pair)

def top (i : ℕ) := Nat.log p.b (p.h * p.c^i)

def lead (i : ℕ) : ℝ := ↑(p.h * p.c^i) / (p.b:ℝ)^(p.top i)

theorem base_pos : 0 < (p.b:ℝ) := by exact_mod_cast lt_trans Nat.zero_lt_one p.hb

theorem lower (i : ℕ) : 1 ≤ p.lead i := by
  apply (le_div_iff₀ (pow_pos p.base_pos (p.top i))).mpr
  have hc : 0 < p.c := Nat.zero_lt_of_lt p.hc
  have x : 0 < p.h * p.c ^ i := mul_pos p.hh (pow_pos hc i)
  rw [one_mul]
  exact_mod_cast Nat.pow_log_le_self p.b x.ne'

theorem upper (i : ℕ) : p.lead i ≤ (p.b:ℝ) := by
  apply (div_le_iff₀ (pow_pos p.base_pos (p.top i))).mpr
  have h := Nat.lt_pow_succ_log_self p.hb (p.h * p.c ^ i)
  rw [pow_succ'] at h
  exact_mod_cast h.le

theorem ordered {i j : ℕ} (h : i ≤ j) : p.top i ≤ p.top j :=
  Nat.log_mono_right (Nat.mul_le_mul_left p.h
    (Nat.pow_le_pow_right (Nat.zero_lt_of_lt p.hc) h))

theorem ratio {i j : ℕ} (h : i ≤ j) :
    ((p.b^(p.top j-p.top i):ℕ):ℝ)*p.lead j = ((p.c^(j-i):ℕ):ℝ)*p.lead i := by
  have l (k : ℕ) : (p.b:ℝ)^p.top k * p.lead k = ↑(p.h*p.c^k) := by
    exact mul_div_cancel₀ _ (pow_pos p.base_pos _).ne'
  apply mul_left_cancel₀ (pow_pos p.base_pos (p.top i)).ne'
  rw [Nat.cast_pow, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (p.ordered h),
    l, mul_left_comm, l, ← Nat.cast_mul]
  rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel h]

abbrev Space := Set.Icc ((1:ℝ)/2) (p.b:ℝ)

def z (i : ℕ) : p.Space :=
  ⟨p.lead i, le_trans (by norm_num : (1:ℝ)/2 ≤ 1) (p.lower i), p.upper i⟩

theorem segment : separated p.z := by
  intro L
  let t := ((p.c^L:ℕ):ℝ)*(p.b:ℝ)
  have ht : 0 < t := mul_pos (by
    exact_mod_cast pow_pos (Nat.zero_lt_of_lt p.hc) L) p.base_pos
  refine ⟨(1/t)/2, by positivity, fun i j hij hj => ?_⟩
  rw [mul_div_cancel₀ _ two_ne_zero, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
  apply (div_le_iff₀' ht).mpr
  refine integral_gap (p.lower i) (p.lower j)
    (p.independent _ (Nat.sub_pos_of_lt hij) _) (p.ratio hij.le) ?_
  have hk : j-i ≤ L := by omega
  have hd : ((p.c^(j-i):ℕ):ℝ) ≤ ((p.c^L:ℕ):ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (Nat.zero_lt_of_lt p.hc) hk
  exact mul_le_mul hd (p.upper i) (le_trans zero_le_one (p.lower i)) (Nat.cast_nonneg _)

end Pair

end Normality
