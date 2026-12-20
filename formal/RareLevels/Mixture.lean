import RareLevels.Raw

/-! Restore the physical weights (l, ε w, ε v) to the raw objective. -/

noncomputable section
namespace RareLevels.Two.Rows
open Finset

variable {I : Type*} [Fintype I] (R : Rows I)
variable {p q l ε w v : ℝ}

def objective (p l α γ : ℝ) :=
  l^(1/p)*R.main + ∑ i, (R.l i * (l*R.first i ^ p + α*R.H^p)^(1/p) +
    R.r i * (l*R.first i ^ p + γ*R.G^p)^(1/p) +
    R.m i * (l*R.first i ^ p + (α*R.H^p + γ*R.G^p))^(1/p))

omit [Fintype I] in
theorem first_nonneg (h : R.Valid) (i : Option I) : 0 ≤ R.first i := by
  cases i
  · exact le_rfl
  · exact (h.height _).le

theorem rescale (h : R.Valid) (p : ℝ) (hl : 0 < l) (hε : 0 < ε)
    (hw : 0 < w) (hv : 0 < v) :
    R.objective p l (ε*w) (ε*v) = l^(1/p) * R.value p (ε/l*w) (ε/l*v) := by
  rw [objective,value,mul_add,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have h₀ := Real.rpow_nonneg (R.first_nonneg h i) p
  have h₁ := Real.rpow_pos_of_pos h.left p
  have h₂ := Real.rpow_pos_of_pos h.right p
  have he (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
      (l*x+ε*z)^(1/p) = l^(1/p)*(x+(ε/l)*z)^(1/p) := by
    rw [show l*x+ε*z=l*(x+(ε/l)*z) by field_simp,
      Real.mul_rpow hl.le (by positivity)]
  rw [mul_assoc ε w,mul_assoc ε v,← mul_add ε,
    he _ _ h₀ (mul_pos hw h₁).le,he _ _ h₀ (mul_pos hv h₂).le,
    he _ _ h₀ (add_pos (mul_pos hw h₁) (mul_pos hv h₂)).le]
  simp only [mul_add,mul_assoc]
  ring

theorem rescale_power (h : R.Valid) (hpq : p.HolderConjugate q)
    (hl : 0 < l) (hε : 0 < ε) (hw : 0 < w) (hv : 0 < v) :
    (R.objective p l (ε*w) (ε*v))^p = l * (R.value p (ε/l*w) (ε/l*v))^p := by
  have h₁ : 0 ≤ R.value p (ε/l*w) (ε/l*v) := by
    have ha := Real.rpow_pos_of_pos h.left p
    have hb := Real.rpow_pos_of_pos h.right p
    refine add_nonneg h.axis (sum_nonneg fun i _ => ?_)
    have hi := Real.rpow_nonneg (R.first_nonneg h i) p
    exact add_nonneg (add_nonneg (mul_nonneg (h.L i) (by positivity))
      (mul_nonneg (h.R' i) (by positivity))) (mul_nonneg (h.M i) (by positivity))
  rw [rescale R h p hl hε hw hv,Real.mul_rpow (Real.rpow_nonneg hl.le _) h₁,
    one_div,Real.rpow_inv_rpow hl.le hpq.pos.ne']

theorem rescale_quota (hpq : p.HolderConjugate q) (hl : 0 < l) (hε : 0 < ε)
    (hw : 0 < w) (hv : 0 < v) (hwv : w+v=1) (a : ℕ) :
    l*(quota p q (ε/l*w) (ε/l*v) a)^p =
      (l^(1/p) + (1/p)*l^(1/p-1)*q^(p-1)*a*ε)^p := by
  have he : 1-1/q=1/p := by
    simp only [one_div]
    linarith only [hpq.inv_add_inv_eq_one]
  have h₁ : 0 ≤ quota p q (ε/l*w) (ε/l*v) a := by
    have hp := hpq.pos
    have hq := hpq.symm.pos
    rw [quota,he]
    positivity
  have h₂ : l^(1/p)+(1/p)*l^(1/p-1)*q^(p-1)*a*ε =
      l^(1/p)*quota p q (ε/l*w) (ε/l*v) a := by
    rw [quota,← mul_add (ε/l),hwv,he,Real.rpow_sub_one hl.ne']
    ring
  rw [h₂,Real.mul_rpow (Real.rpow_nonneg hl.le _) h₁,one_div,Real.rpow_inv_rpow hl.le hpq.pos.ne']

end RareLevels.Two.Rows
