import ThreeIndicators.FinalStage

/-!
Monotonicity of the positive final-stage kernel. Finite differences
replace derivatives, including at the ends of the comparison box.
-/

noncomputable section
namespace ThreeIndicators

def factor (x a b l : ℝ) := 1 + x/l - 2*x/(l+x+a+b)

variable {x a b l a' b' l' : ℝ}

theorem phi_symmetric (x a b l : ℝ) : phi x a b l = phi x b a l := by
  simp only [phi,add_comm a b,add_right_comm (l+x) a b,mul_comm a b]

theorem phi_positive (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) :
    0 < phi x a b l := by
  unfold phi
  positivity

theorem phi_eq (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) :
    phi x a b l = factor x a b l / (a*b+x*l) := by
  have : 0 < l+x+a+b := by positivity
  unfold phi factor
  field_simp
  ring

theorem factor_positive (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) :
    0 < factor x a b l := by
  have h := phi_positive hx ha hb hl
  rw [phi_eq hx ha hb hl] at h
  exact (div_pos_iff_of_pos_right (by positivity)).mp h

theorem factor_floor (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (hab : x ≤ a+b) : 3*x ≤ (l+x+a+b) * factor x a b l := by
  have : 0 < l+x+a+b := by positivity
  unfold factor
  field_simp
  nlinarith [sq_nonneg (l-x),mul_le_mul_of_nonneg_left hab hl.le]

theorem factor_delta (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (haa : a ≤ a') :
    factor x a' b l - factor x a b l =
      (a'-a) * (2*x / ((l+x+a+b)*(l+x+a'+b))) := by
  have ha' := ha.trans_le haa
  have : 0 < l+x+a+b := by positivity
  have : 0 < l+x+a'+b := by positivity
  unfold factor
  field_simp
  ring

theorem factor_slope (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (hab : x ≤ a+b) (hbx : 2*x ≤ 3*b) (haa : a ≤ a') :
    2*x / ((l+x+a+b)*(l+x+a'+b)) * (a*b+x*l) ≤ b * factor x a b l := by
  have ha' := ha.trans_le haa
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have h₁ : 2*(a*b+x*l) ≤ 3*b*(l+x+a'+b) := by
    nlinarith [mul_le_mul_of_nonneg_right hbx hl.le, mul_le_mul_of_nonneg_right haa hb.le]
  calc
    _ ≤ x * (3*b*(l+x+a'+b)) := by
      rw [mul_assoc 2 x,mul_left_comm]
      exact mul_le_mul_of_nonneg_left h₁ hx.le
    _ = b*(l+x+a'+b)*(3*x) := by ring
    _ ≤ b*(l+x+a'+b)*((l+x+a+b)*factor x a b l) :=
      mul_le_mul_of_nonneg_left (factor_floor hx ha hb hl hab) (by positivity)
    _ = _ := by ring

theorem phi_decreases_a (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (hax : 2*x ≤ 3*a) (hbx : 2*x ≤ 3*b) (haa : a ≤ a') :
    phi x a' b l ≤ phi x a b l := by
  have ha' := ha.trans_le haa
  rw [phi_eq hx ha' hb hl,phi_eq hx ha hb hl,div_le_div_iff₀ (by positivity) (by positivity)]
  have hd := factor_delta hx ha hb hl haa
  have hs := factor_slope hx ha hb hl (by linarith) hbx haa
  have hi := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr haa)
  rw [← mul_assoc,← hd] at hi
  linarith only [hi]

end ThreeIndicators
