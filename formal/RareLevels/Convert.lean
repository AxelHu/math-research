import RareLevels.Rows

/-! Convert the raw weighted powers to the column increments and
the two directional contributions. All identities are deterministic. -/

noncomputable section
namespace RareLevels.Two.Rows

variable {p q α γ h U a b z : ℝ}

theorem rate_eq (p α : ℝ) (hh : 0 < h) (hU : 0 < U) :
    rate p α (h/U) = α * U^p / h^p := by
  rw [rate,Real.div_rpow hh.le hU.le,div_div_eq_mul_div]

theorem root_increment (hpq : p.HolderConjugate q) (hh : 0 < h)
    (hz : 0 ≤ z) (f : ℝ) :
    f*(h^p+z)^(1/p) = h*f + gain (1/q) (z/h^p) (h*f) := by
  have he : 1-1/q=1/p := by
    simp only [one_div]
    linarith only [hpq.inv_add_inv_eq_one]
  have ht := Real.rpow_pos_of_pos hh p
  have hv : 0 ≤ 1+z/h^p := by positivity
  have hu : (h^p)^(1/p)=h := by rw [one_div,Real.rpow_rpow_inv hh.le hpq.pos.ne']
  rw [gain,he,show h^p+z=h^p*(1+z/h^p) by field_simp,
    Real.mul_rpow ht.le hv,hu]
  ring

theorem root_free (hpq : p.HolderConjugate q) (hα : 0 < α) (hU : 0 < U) :
    (α*U^p)^(1/p)=α^(1/p)*U := by
  rw [Real.mul_rpow hα.le (Real.rpow_nonneg hU.le _),one_div,
    Real.rpow_rpow_inv hU.le hpq.pos.ne']

theorem mean_power (hpq : p.HolderConjugate q) (ha : 0 < a) :
    a^(1/p) * a^(1/q) = a := by
  rw [← Real.rpow_add ha,one_div,one_div,hpq.inv_add_inv_eq_one,Real.rpow_one]

theorem mean_split (hpq : p.HolderConjugate q) (ha : 0 < a) (hb : 0 < b) :
    a^(1/p) * (a/(a+b))^(1/q) + b^(1/p)*(1-a/(a+b))^(1/q) = (a+b)^(1/p) := by
  have ht := add_pos ha hb
  have h : 1-a/(a+b)=b/(a+b) := by field_simp; ring
  rw [h,Real.div_rpow ha.le ht.le,Real.div_rpow hb.le ht.le,
    ← mul_div_assoc,← mul_div_assoc,mean_power hpq ha,mean_power hpq hb,
    ← add_div,div_eq_iff (Real.rpow_pos_of_pos ht _).ne']
  exact (mean_power hpq ht).symm

variable {I : Type*} {R : Rows I}

theorem parameter_open (p : ℝ) (h : R.Valid) (hα : 0 < α) (hγ : 0 < γ) :
    R.parameter p α γ ∈ Set.Ioo (0:ℝ) 1 := by
  have hl := mul_pos hα (Real.rpow_pos_of_pos h.left p)
  have hr := mul_pos hγ (Real.rpow_pos_of_pos h.right p)
  exact ⟨div_pos hl (add_pos hl hr),(div_lt_one (add_pos hl hr)).mpr
    (lt_add_of_pos_right _ hr)⟩

theorem ratios_compatible (p α γ : ℝ) (h : R.Valid) :
    compatible p α γ (R.parameter p α γ) R.s R.t := by
  intro i
  have hh := Real.rpow_pos_of_pos (h.height i) p
  rw [s,t,rate_eq p α (h.height i) h.left,rate_eq p γ (h.height i) h.right,
    ← add_div,div_div_div_cancel_right₀ hh.ne',parameter]

theorem free_identity (hpq : p.HolderConjugate q) (h : R.Valid)
    (hα : 0 < α) (hγ : 0 < γ) :
    firstFree p q α γ (R.parameter p α γ) R.free =
      R.l none * (α*R.H^p)^(1/p) + R.r none * (γ*R.G^p)^(1/p) +
        R.m none * (α*R.H^p+γ*R.G^p)^(1/p) := by
  have hl := mul_pos hα (Real.rpow_pos_of_pos h.left p)
  have hr := mul_pos hγ (Real.rpow_pos_of_pos h.right p)
  rw [← mean_split hpq hl hr,root_free hpq hα h.left,root_free hpq hγ h.right]
  simp only [firstFree,Fintype.sum_bool,free,rare,direction,mean,parameter,
    Bool.false_eq_true,if_false,if_true,Bool.not_true,Bool.not_false,add_zero]
  ring

end RareLevels.Two.Rows
