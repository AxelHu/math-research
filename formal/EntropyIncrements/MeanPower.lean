import EntropyIncrements.ExactPower

/-!
# From shifted powers to arithmetic mean entropy gains
-/

open Finset Filter Real
open scoped Topology
noncomputable section

namespace EntropyIncrements

variable {J : Type*} [Fintype J] {w L : J → ℝ} {m H h : ℝ}

theorem exp_support (x y : ℝ) : exp x + exp x*(y-x) ≤ exp y := by
  have hi := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add,add_sub_cancel] at hi
  linarith only [hi]

theorem shifted_support (hm : 0 ≤ m) (z : ℝ) :
    shifted m + 2*(exp m-1)*exp m*(z-m) ≤ shifted z := by
  have hp := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hm)
  unfold shifted
  linarith only [mul_le_mul_of_nonneg_left (exp_support m z) hp,sq_nonneg (exp z-exp m)]

theorem aggregate_power (hw : ∀ j, 0 ≤ w j) (hm : 0 ≤ m)
    (hmean : ∑ j, w j * L j = (∑ j, w j) * m) :
    (∑ j, w j)*shifted m ≤ ∑ j, w j * shifted (L j) := by
  let d := 2*(exp m-1)*exp m
  have hs : ∑ j, w j*(L j-m) = 0 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib,hmean,← sum_mul,sub_self]
  calc
    _ = (∑ j, w j)*shifted m + d * (∑ j, w j*(L j-m)) := by rw [hs,mul_zero,add_zero]
    _ = ∑ j, w j * (shifted m + d*(L j-m)) := by
      rw [sum_mul,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (shifted_support hm _) (hw j)

theorem interpolate_exp {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (h : ℝ) :
    exp (h*(1-p)) ≤ (1-p)*exp h+p := by
  let x := h*(1-p)
  have h₁ := mul_le_mul_of_nonneg_left (exp_support x h) (sub_nonneg.mpr hp.2)
  have h₂ := mul_le_mul_of_nonneg_left (exp_support x 0) hp.1
  rw [exp_zero] at h₂
  unfold x at *
  linarith only [h₁,h₂]

def increment (m h : ℝ) := h + log (1 - (1-exp (-h))*exp (-m))

theorem increment_eq (m h : ℝ) (hm : 0 ≤ m) :
    increment m h + m = log (1+exp h*(exp m-1)) := by
  have hv := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hm)
  have hpos : 0 < 1+exp h*(exp m-1) := by positivity
  have he : (1+exp h*(exp m-1)) / exp (h+m) = 1-(1-exp (-h))*exp (-m) := by
    rw [exp_add,exp_neg,exp_neg]
    field_simp
    ring
  rw [increment,← he,log_div hpos.ne' (exp_pos _).ne',log_exp]
  ring

theorem increment_lower (hm : 0 ≤ m) (h : ℝ) :
    h*(1-exp (-m)) ≤ increment m h := by
  have h₁ := interpolate_exp (p := exp (-m))
    ⟨(exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hm)⟩ h
  suffices h*(1-exp (-m))+m ≤ increment m h + m by linarith only [this]
  rw [increment_eq m h hm,← exp_le_exp,exp_add]
  have hv := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hm)
  rw [exp_log (by positivity)]
  have he : exp (-m) * exp m = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  linarith only [mul_le_mul_of_nonneg_right h₁ (exp_pos m).le,
    he,congrArg (fun x => exp h*x) he]

theorem gain_iff (hm : 0 ≤ m) (hh : 0 ≤ H) (h : ℝ) :
    (exp (2*h)*shifted m ≤ shifted H ↔ increment m h ≤ H-m) ∧
    (exp (2*h)*shifted m < shifted H ↔ increment m h < H-m) := by
  have hv := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hm)
  have ha : 0 ≤ exp h*(exp m-1) := by positivity
  have hb := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hh)
  have hc := add_pos_of_pos_of_nonneg zero_lt_one ha
  rw [shifted,shifted,two_mul,exp_add,← sq,← mul_pow,
    sq_le_sq₀ ha hb,sq_lt_sq₀ ha hb,
    (le_sub_iff_add_le : increment m h ≤ H-m ↔ _),
    (lt_sub_iff_add_lt : increment m h < H-m ↔ _),
    increment_eq m h hm,log_le_iff_le_exp hc,log_lt_iff_lt_exp hc]
  constructor <;> constructor <;> intro hi <;> linarith only [hi]

end EntropyIncrements
