import RareLevels.Charge

/-! From an explicit hinge moment to the upper bound used to charge
each positive ratio. This step also works for orders below two. -/

noncomputable section
namespace RareLevels
open MeasureTheory

variable {p q l s w : ℝ}

theorem increment {x β : ℝ} (hx : 0 < x) (hw : 0 ≤ w) (hb : 0 ≤ β) (hb' : β ≤ 1) :
    (x+w)^β-x^β ≤ β*x^(β-1)*w := by
  have hv := div_nonneg hw hx.le
  have h := mul_le_mul_of_nonneg_left
    (rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ w/x) hb hb')
    (Real.rpow_nonneg hx.le β)
  rw [← Real.mul_rpow hx.le (by positivity : 0 ≤ 1+w/x),
    show x*(1+w/x) = x+w by field_simp] at h
  rw [Real.rpow_sub_one hx.ne']
  field_simp at h ⊢
  linarith only [h]

theorem hinge_moment (hpq : p.HolderConjugate q) (hl : 0 < l) (hs : 0 < s) (hw : 0 ≤ w) :
    (l*s^p+w)^(1/p)-s*l^(1/p) ≤ (1/p*l^(1/p-1)*w)*s^(1-p) := by
  have hp := hpq.pos
  have hb : 1/p ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using hpq.lt.le)
  have ht := Real.rpow_pos_of_pos hs p
  have h := increment (mul_pos hl ht) hw (one_div_nonneg.mpr hp.le) hb
  have h₁ : (s^p)^(1/p)=s := by
    rw [← Real.rpow_mul hs.le,mul_one_div_cancel hp.ne',Real.rpow_one]
  have h₂ : (s^p)^(1/p-1)=s^(1-p) := by
    rw [← Real.rpow_mul hs.le,mul_sub,mul_one_div_cancel hp.ne',mul_one]
  rw [Real.mul_rpow hl.le ht.le,Real.mul_rpow hl.le ht.le,h₁,h₂] at h
  linarith only [h]

end RareLevels
