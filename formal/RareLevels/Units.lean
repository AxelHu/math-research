import RareLevels.Coupled

/-! Units for a positive first height. Dividing all weights by the
first weight leaves the first coefficient one. A mass in this file
already includes its positive first height. -/

noncomputable section
namespace RareLevels.Two

def unit (p q A : ℝ) := A*q^(p-1)
def rate (p α s : ℝ) := α/s^p
def scaled (p q A s f : ℝ) := f/(unit p q A*s^p)

variable {p q A s α f m z : ℝ}

theorem unit_pos (hpq : p.HolderConjugate q) (ha : 0 < A) :
    0 < unit p q A := mul_pos ha (Real.rpow_pos_of_pos hpq.symm.pos _)

theorem rate_pos (p : ℝ) (hα : 0 < α) (hs : 0 < s) :
    0 < rate p α s := div_pos hα (Real.rpow_pos_of_pos hs _)

theorem scaled_nonneg (hpq : p.HolderConjugate q) (ha : 0 < A)
    (hs : 0 < s) (hf : 0 ≤ f) : 0 ≤ scaled p q A s f :=
  div_nonneg hf (mul_pos (unit_pos hpq ha) (Real.rpow_pos_of_pos hs _)).le

theorem scaled_weight (hpq : p.HolderConjugate q) (ha : 0 < A)
    (hs : 0 < s) (α f : ℝ) :
    α * scaled p q A s f = f/unit p q A * rate p α s := by
  have hk := unit_pos hpq ha
  have h := Real.rpow_pos_of_pos hs p
  unfold scaled rate
  field_simp

theorem same_mass (hpq : p.HolderConjugate q) (ha : 0 < A)
    (hs : 0 < s) (α f m : ℝ) :
    α * (scaled p q A s (f+m)-scaled p q A s f) = m/unit p q A * rate p α s := by
  rw [mul_sub,scaled_weight hpq ha hs,scaled_weight hpq ha hs]
  ring

theorem cap_unit (hpq : p.HolderConjugate q) (hs : 0 < s) (A : ℝ) :
    cap p q A s = unit p q A * s^(p-1) := by
  rw [cap,unit,Real.mul_rpow hpq.symm.pos.le hs.le,mul_assoc]

theorem cap_scaled (hpq : p.HolderConjugate q) (ha : 0 < A)
    (hs : 0 < s) (f : ℝ) :
    cap p q A s * scaled p q A s f = f/s := by
  have hk := unit_pos hpq ha
  have h := Real.rpow_pos_of_pos hs p
  rw [cap_unit hpq hs,Real.rpow_sub_one hs.ne',scaled]
  field_simp

theorem cap_mean (hpq : p.HolderConjugate q) (hs : 0 < s) (hα : 0 < α) (A : ℝ) :
    cap p q A s * α^(1/p) = unit p q A * α * (rate p α s)^(-(1/q)) := by
  have h : p*(1/q)=p-1 := by
    rw [← mul_div_assoc,mul_one,div_eq_iff hpq.symm.pos.ne']
    linarith only [hpq.mul_eq_add]
  have h₁ : 1/p = 1-1/q := by
    simp only [one_div]
    linarith only [hpq.inv_add_inv_eq_one]
  have hs' := Real.rpow_pos_of_pos hs p
  have h₂ := Real.rpow_pos_of_pos hs (p-1)
  have h₃ := Real.rpow_pos_of_pos hα (1/q)
  rw [rate,cap_unit hpq hs,h₁,Real.rpow_sub hα,Real.rpow_one,
    Real.rpow_neg (div_pos hα hs').le,Real.div_rpow hα.le hs'.le,
    ← Real.rpow_mul hs.le,h]
  field_simp

theorem retention_unit (hpq : p.HolderConjugate q) (ha : 0 < A)
    (hs : 0 < s) (hα : 0 < α) (hf : 0 ≤ f) :
    keep q A s (f/s)*α^(1/p) =
      unit p q A * α * (rate p α s)^(-(1/q)) * retained (1/q) (scaled p q A s f) := by
  rw [← cap_scaled hpq ha hs,keep_scaled hpq ha.le hs.le (scaled_nonneg hpq ha hs hf),
    ← cap_mean hpq hs hα]
  ring

theorem winner_factor {a : ℝ} (ha : 0 < a) (hz : 0 < z) (u : ℝ) :
    a^(-u)*(a/z)^u = z^(-u) := by
  have ht := Real.rpow_pos_of_pos ha u
  have ht' := Real.rpow_pos_of_pos hz u
  rw [Real.rpow_neg ha.le,Real.rpow_neg hz.le,Real.div_rpow ha.le hz.le]
  field_simp

end RareLevels.Two
