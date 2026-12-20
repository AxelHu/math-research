import ThreeIndicators.Kernel

/-! The final-stage kernel is antitone on the root comparison box. -/

noncomputable section
namespace ThreeIndicators

variable {x a b l a' b' l' : ℝ}

theorem factor_decreases_l (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (hab : 2*l' ≤ 3*(a+b)) (hll : l ≤ l') :
    factor x a b l' ≤ factor x a b l := by
  have hl' := hl.trans_le hll
  have ht : 3*l ≤ 2*(l+x+a+b) := by linarith
  have ht' : 3*l' ≤ 2*(l'+x+a+b) := by linarith
  have hg : 2*(l*l') ≤ (l+x+a+b)*(l'+x+a+b) := by
    nlinarith only [mul_le_mul ht ht' (by positivity) (by positivity),mul_pos hl hl']
  have h : 2*x/((l+x+a+b)*(l'+x+a+b)) ≤ x/(l*l') := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hg hx.le]
  have he : factor x a b l - factor x a b l' =
      (l'-l) * (x/(l*l') - 2*x/((l+x+a+b)*(l'+x+a+b))) := by
    have : 0 < l+x+a+b := by positivity
    have : 0 < l'+x+a+b := by positivity
    unfold factor
    field_simp
    ring
  rw [← sub_nonneg,he]
  exact mul_nonneg (sub_nonneg.mpr hll) (sub_nonneg.mpr h)

theorem phi_decreases_l (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (hab : 2*l' ≤ 3*(a+b)) (hll : l ≤ l') :
    phi x a b l' ≤ phi x a b l := by
  have hl' := hl.trans_le hll
  rw [phi_eq hx ha hb hl',phi_eq hx ha hb hl]
  exact div_le_div₀ (factor_positive hx ha hb hl).le (factor_decreases_l hx ha hb hl hab hll)
    (by positivity) (by linarith only [mul_le_mul_of_nonneg_left hll hx.le])

theorem phi_comparison (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (hax : 2*x ≤ 3*a) (hbx : 2*x ≤ 3*b) (hab : 2*l' ≤ 3*(a+b))
    (haa : a ≤ a') (hbb : b ≤ b') (hll : l ≤ l') :
    phi x a' b' l' ≤ phi x a b l := by
  calc
    _ ≤ phi x a' b' l :=
      phi_decreases_l hx (ha.trans_le haa) (hb.trans_le hbb) hl (by linarith) hll
    _ ≤ phi x a b' l :=
      phi_decreases_a hx ha (hb.trans_le hbb) hl hax (by linarith) haa
    _ ≤ phi x a b l := by
      rw [phi_symmetric x a b',phi_symmetric x a b]
      exact phi_decreases_a hx hb ha hl hbx hax hbb

end ThreeIndicators
