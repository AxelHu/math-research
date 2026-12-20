import SeparatedIndicators.Threshold

/-! The adjacent criterion in dimensionless form and its uniform strict region. -/

noncomputable section
namespace SeparatedIndicators

variable {p q u M : ℝ}

theorem criterion (a b : Layer) (q : ℝ) :
    safe q a b ↔ admissible q (b.h/a.h) (charge b / charge a) := by
  have ha := a.pos_h
  have hb := b.pos_h
  have hc := charge_pos a
  have hp := Real.rpow_pos_of_pos hc q
  have he : b.h/a.h + charge b/charge a = charge (merge a b)/charge a := by
    rw [show charge (merge a b) = b.h*a.m + charge b from mul_add _ _ _,add_div]
    congr 1
    unfold charge
    have hm := a.pos_m
    field_simp
  rw [safe,price_eq,price_eq,price_eq,admissible,he,
    Real.div_rpow (charge_pos _).le hc.le,Real.div_rpow (charge_pos _).le hc.le]
  change _ / b.h ≤ _ / a.h + _ / b.h ↔ _
  field_simp

theorem smaller_height (hq : 1 < q) {v r : ℝ} (hv : 0 < v) (hr : 0 < r)
    (hle : v ≤ u) (ht : (u+r)^q < u+r^q) :
    (v+r)^q < v+r^q := by
  rcases hle.eq_or_lt with rfl|h
  · exact ht
  have he : sec q r (v+r) < sec q r (u+r) :=
    (strictConvexOn_rpow hq).secant_strict_mono_aux2
      (Set.mem_Ici.mpr hr.le) (Set.mem_Ici.mpr (by linarith : 0 ≤ u+r))
      (lt_add_of_pos_left r hv) (add_lt_add_left h r)
  have hu := hv.trans h
  have hx : sec q r (u+r) < 1 := by
    rwa [sec,add_sub_cancel_right,div_lt_iff₀ hu,one_mul,sub_lt_iff_lt_add]
  have hl := he.trans hx
  rwa [sec,add_sub_cancel_right,div_lt_iff₀ hv,one_mul,sub_lt_iff_lt_add] at hl

theorem strict_condition (hpq : p.HolderConjugate q) (a b : Layer) (hM : 0 < M)
    (hc : u ≤ cutoff p q M) (hh : b.h/a.h ≤ u) (ht : (charge b / charge a)^q < M*u) :
    (b.h/a.h + charge b / charge a)^q < b.h/a.h + (charge b / charge a)^q := by
  have hv := div_pos b.pos_h a.pos_h
  have hr := div_pos (charge_pos b) (charge_pos a)
  exact smaller_height hpq.symm.lt hv hr hh (below_cutoff hpq (hv.trans_le hh) hM hr hc ht)

theorem safe_of_cutoff (hpq : p.HolderConjugate q) (a b : Layer) (hM : 0 < M)
    (hc : u ≤ cutoff p q M) (hh : b.h/a.h ≤ u) (ht : (charge b / charge a)^q < M*u) :
    safe q a b :=
  (criterion a b q).mpr (strict_condition hpq a b hM hc hh ht).le

end SeparatedIndicators
