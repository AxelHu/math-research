import TwoIndicators.Peak

/-!
Location of the peak, from inversion of the unit circle and strict
comparison after rescaling both endpoints. Here c and d denote the
two p-th roots of the weights, so the first weight is c^p.
-/

noncomputable section
namespace TwoIndicators

open Set

variable {p q c d t a b z : ℝ}

theorem scaled_chord_lower (hq : 1 < q) (ha : 0 < a) (hab : a < b)
    (hz : 0 < z) (hz' : z < 1) (he : a*b = z*z) :
    z^(q-1) < arcChord q a b := by
  have h₁ := div_pos ha hz
  have h₂ := div_lt_div_of_pos_right hab hz
  have hprod : a/z * (b/z) = 1 := by
    rw [div_mul_div_comm, he,div_self (mul_pos hz hz).ne']
  have hh := chord_shrinks hq h₁ h₂ hz hz'
  rw [one_mul, one_mul, Real.one_rpow, div_one, chord_eq_one hq h₁ h₂ hprod,
    mul_div_cancel₀ _ hz.ne', mul_div_cancel₀ _ hz.ne',
    one_lt_div (Real.rpow_pos_of_pos hz _)] at hh
  exact hh

theorem equal_angle {R : ℝ} (hpq : p.HolderConjugate q) (w : Arc p c d)
    (h : Arc q R R) :
    lower p c d R R * upper p c d R R = (d/c)^(p-1) * (d/c)^(p-1) := by
  have hR := h.1
  have hR' := sub_pos.mpr (h.left_lt hpq.symm.lt)
  have hc := w.1
  have hd := w.2.1
  rw [lower, upper, ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

theorem center_arc (hq : 1 < q) :
    Arc q ((1/2:ℝ)^q⁻¹) ((1/2:ℝ)^q⁻¹) :=
  weights_arc (by linarith) (by norm_num) (by norm_num) (by norm_num)

theorem center_uniform (hpq : p.HolderConjugate q) (w : Arc p c c) :
    ratioAt p q c c (1/2) = c/c := by
  have h := center_arc hpq.symm.lt
  have he := equal_angle hpq w h
  obtain ⟨ha,hab⟩ := endpoints hpq w h
  rw [div_self w.1.ne', Real.one_rpow, one_mul] at he
  rw [ratioAt,show (1:ℝ)-1/2=1/2 by norm_num,ratio,
    div_self h.1.ne',Real.one_rpow,div_one,div_self w.1.ne']
  exact chord_eq_one hpq.symm.lt ha hab he

theorem center_positive (hpq : p.HolderConjugate q) (w : Arc p c d) (hdc : d < c) :
    d/c < ratioAt p q c d (1/2) := by
  have h := center_arc hpq.symm.lt
  obtain ⟨ha,hab⟩ := endpoints hpq w h
  have h₀ := div_pos w.2.1 w.1
  have h₁ := Real.rpow_pos_of_pos h₀ (p-1)
  have h₂ := Real.rpow_lt_one h₀.le ((div_lt_one w.1).2 hdc) hpq.sub_one_pos
  have he : (p-1)*(q-1)=1 := by linarith [hpq.mul_eq_add]
  have hh := scaled_chord_lower hpq.symm.lt ha hab h₁ h₂ (equal_angle hpq w h)
  rw [← Real.rpow_mul h₀.le,he,Real.rpow_one] at hh
  rw [ratioAt,show (1:ℝ)-1/2=1/2 by norm_num,ratio,
    div_self h.1.ne',Real.one_rpow,div_one]
  exact hh

theorem unit_arc (hpq : p.HolderConjugate q) (w : Arc p c d) :
    Arc q (c^(p-1)) (d^(p-1)) := by
  refine ⟨Real.rpow_pos_of_pos w.1 _,Real.rpow_pos_of_pos w.2.1 _,?_⟩
  rw [← Real.rpow_mul w.1.le,← Real.rpow_mul w.2.1.le,hpq.sub_one_mul_conj,w.2.2]

theorem unit_negative (hpq : p.HolderConjugate q) (w : Arc p c d) (hdc : d < c) :
    ratioAt p q c d (c^p) < d/c := by
  have h := center_arc hpq.symm.lt
  have h' := unit_arc hpq w
  have hc := w.1
  have hd := w.2.1
  have hz : (1/2:ℝ)^q⁻¹ / (1/2:ℝ)^q⁻¹ < c^(p-1)/d^(p-1) := by
    rw [div_self h.1.ne',one_lt_div h'.2.1]
    exact Real.rpow_lt_rpow hd.le hdc hpq.sub_one_pos
  obtain ⟨h₁,h₂⟩ := shifted_endpoints hpq w h h' hz
  obtain ⟨ha,hab⟩ := endpoints hpq w h'
  obtain ⟨hA,hAB⟩ := endpoints hpq w h
  have h₀ := div_pos hc hd
  have h₃ := div_pos h'.1 h'.2.1
  have hlt := mul_lt_mul_of_pos_left h₂ (div_pos ha h₃)
  have hlt' := mul_lt_mul_of_pos_right h₁
    (div_pos (hA.trans hAB) (div_pos h.1 h.2.1))
  have hprod := hlt.trans hlt'
  rw [div_self h.1.ne',div_one,div_one,equal_angle hpq w h,div_mul_div_comm,
    div_lt_iff₀ (mul_pos h₃ h₃)] at hprod
  have hmul : (d/c)^(p-1) * (c^(p-1)/d^(p-1)) = 1 := by
    rw [Real.div_rpow hd.le hc.le]
    field_simp
  rw [show (d/c)^(p-1)*(d/c)^(p-1)*(c^(p-1)/d^(p-1)*(c^(p-1)/d^(p-1))) =
      ((d/c)^(p-1)*(c^(p-1)/d^(p-1)))^2 by ring,hmul,one_pow] at hprod
  have hch := chord_below_one hpq.symm.lt ha hab hprod
  have he : (p-1)*(q-1)=1 := by linarith [hpq.mul_eq_add]
  have hr : (c^(p-1)/d^(p-1))^(q-1) = c/d := by
    rw [← Real.div_rpow hc.le hd.le,← Real.rpow_mul h₀.le,he,Real.rpow_one]
  rw [ratioAt,show 1-c^p=d^p by linarith [w.2.2],
    ← Real.rpow_mul hc.le,← Real.rpow_mul hd.le,← div_eq_mul_inv,
    hpq.div_conj_eq_sub_one,ratio,hr,div_lt_iff₀ h₀]
  rw [show d/c*(c/d) = 1 by field_simp]
  exact hch

end TwoIndicators
