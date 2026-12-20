import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Entropy and the finite Gibbs law in bits. The summation index is the
support of distinct products. No multiplicity of spellings occurs. -/

noncomputable section
namespace DistinctPressure.Pressure
open Finset

variable {α : Type*}

def bits (x : ℝ) : ℝ := Real.log x / Real.log 2

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

@[simp] theorem bits_one : bits 1 = 0 := by simp [bits]

@[simp] theorem bits_two : bits 2 = 1 := div_self log_two_pos.ne'

theorem bits_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : bits x ≤ bits y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) log_two_pos.le

theorem bits_le_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bits x ≤ bits y ↔ x ≤ y := by
  rw [bits, bits, div_le_div_iff_of_pos_right log_two_pos, Real.log_le_log_iff hx hy]

theorem bits_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bits (x * y) = bits x + bits y := by
  rw [bits, Real.log_mul hx.ne' hy.ne', add_div]; rfl

theorem bits_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bits (x / y) = bits x - bits y := by
  rw [bits, Real.log_div hx.ne' hy.ne', sub_div]; rfl

theorem bits_rpow {x : ℝ} (hx : 0 < x) (s : ℝ) : bits (x ^ s) = s * bits x := by
  rw [bits, bits, Real.log_rpow hx, mul_div_assoc]

theorem bits_pow (x : ℝ) (n : ℕ) : bits (x ^ n) = n * bits x := by
  rw [bits, bits, Real.log_pow, mul_div_assoc]

@[simp] theorem bits_two_rpow (s : ℝ) : bits (2 ^ s) = s := by
  rw [bits_rpow (by norm_num : (0 : ℝ) < 2), bits_two, mul_one]

/-- Real contraction loss in bits. -/
def loss (w : α → ℝ) (a : α) : ℝ := -bits (w a)

def entropy (S : Finset α) (p : α → ℝ) : ℝ :=
  ∑ a ∈ S, p a * (-bits (p a))

def meanLoss (S : Finset α) (p w : α → ℝ) : ℝ :=
  ∑ a ∈ S, p a * loss w a

def part (S : Finset α) (w : α → ℝ) (s : ℝ) : ℝ :=
  ∑ a ∈ S, (w a) ^ s

open scoped Classical in
/-- The values outside the indicated support are zero. -/
def gibbs (S : Finset α) (w : α → ℝ) (s : ℝ) (a : α) : ℝ :=
  if a ∈ S then (w a) ^ s / part S w s else 0

variable {S : Finset α} {w : α → ℝ} {s : ℝ} {a : α}

theorem part_pos (hne : S.Nonempty) (hw : ∀ a ∈ S, 0 < w a) (s : ℝ) :
    0 < part S w s :=
  sum_pos (fun a ha => Real.rpow_pos_of_pos (hw a ha) s) hne

theorem gibbs_mem (ha : a ∈ S) :
    gibbs S w s a = (w a) ^ s / part S w s := by
  rw [gibbs, if_pos ha]

theorem gibbs_not_mem (ha : a ∉ S) : gibbs S w s a = 0 := by
  rw [gibbs, if_neg ha]

theorem gibbs_pos (hw : ∀ a ∈ S, 0 < w a) (ha : a ∈ S) (s : ℝ) :
    0 < gibbs S w s a := by
  rw [gibbs_mem ha]
  exact div_pos (Real.rpow_pos_of_pos (hw a ha) s) (part_pos ⟨a, ha⟩ hw s)

theorem gibbs_sum (hne : S.Nonempty) (hw : ∀ a ∈ S, 0 < w a) (s : ℝ) :
    ∑ a ∈ S, gibbs S w s a = 1 := by
  calc
    _ = ∑ a ∈ S, (w a) ^ s * (part S w s)⁻¹ := by
      exact sum_congr rfl (fun a ha => (gibbs_mem ha).trans (div_eq_mul_inv _ _))
    _ = 1 := by
      rw [← Finset.sum_mul]
      exact mul_inv_cancel₀ (part_pos hne hw s).ne'

theorem gibbs_surprise (hw : ∀ a ∈ S, 0 < w a) (ha : a ∈ S) (s : ℝ) :
    -bits (gibbs S w s a) = s * loss w a + bits (part S w s) := by
  rw [gibbs_mem ha, bits_div (Real.rpow_pos_of_pos (hw a ha) s)
    (part_pos ⟨a, ha⟩ hw s), bits_rpow (hw a ha), loss]
  ring

/-- The finite gain identity, before taking any limit. -/
theorem gibbs_gain (hne : S.Nonempty) (hw : ∀ a ∈ S, 0 < w a) (s : ℝ) :
    entropy S (gibbs S w s) - s * meanLoss S (gibbs S w s) w = bits (part S w s) := by
  let p := gibbs S w s
  calc
    _ = ∑ a ∈ S, p a * bits (part S w s) := by
      rw [entropy, meanLoss, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine sum_congr rfl ?_
      intro a ha
      rw [gibbs_surprise hw ha]
      dsimp [p]
      ring
    _ = _ := by rw [← Finset.sum_mul, gibbs_sum hne hw s, one_mul]

theorem weighted_bits_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p * (bits q - bits p) ≤ (q - p) / Real.log 2 := by
  rcases hp.eq_or_lt with h | h
  · subst p
    simpa only [zero_mul, sub_zero] using
      (div_nonneg hq.le log_two_pos.le)
  rw [← bits_div hq h, bits, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ log_two_pos.le
  calc
    _ ≤ p * (q / p - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq h)) h.le
    _ = _ := by rw [mul_sub, mul_div_cancel₀ _ h.ne', mul_one]

/-- No other finite probability distribution has larger gain.
Atoms of mass zero are allowed in the comparison law. -/
theorem gain_le (hne : S.Nonempty) (hw : ∀ a ∈ S, 0 < w a)
    {p : α → ℝ} (hp : ∀ a ∈ S, 0 ≤ p a) (ht : ∑ a ∈ S, p a = 1) (s : ℝ) :
    entropy S p - s * meanLoss S p w ≤ bits (part S w s) := by
  apply sub_nonpos.mp
  calc
    _ = ∑ a ∈ S, p a * (bits (gibbs S w s a) - bits (p a)) := by
      have hh : bits (part S w s) = ∑ a ∈ S, p a * bits (part S w s) := by
        rw [← Finset.sum_mul, ht, one_mul]
      rw [entropy, meanLoss, hh, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine sum_congr rfl ?_
      intro a ha
      have h := gibbs_surprise hw ha s
      rw [show bits (gibbs S w s a) = -(s * loss w a + bits (part S w s)) by linarith]
      ring
    _ ≤ ∑ a ∈ S, (gibbs S w s a - p a) * (Real.log 2)⁻¹ := by
      refine sum_le_sum ?_
      intro a ha
      rw [← div_eq_mul_inv]
      exact weighted_bits_le (hp a ha) (gibbs_pos hw ha s)
    _ = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ht, gibbs_sum hne hw s, sub_self, zero_mul]

end DistinctPressure.Pressure
