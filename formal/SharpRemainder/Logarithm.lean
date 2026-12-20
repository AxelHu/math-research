import SharpRemainder.LogBound

/-! The logarithmic increment dominates its fourth-order part with a
positive fifth-order margin as soon as the nonleader pair mass is positive. -/

noncomputable section
namespace SharpRemainder.Law.State

open SharpRemainder.LogTail

variable (x : State)

def L := Real.log (1+x.w)

theorem L_formula : x.L = Real.log (1-x.b) + Real.log (gen (1/(1-x.b)) x.ζ x.xs) := by
  have hg : 0 < gen x.u x.ζ x.xs :=
    lt_of_lt_of_le zero_lt_one (gen_ge_one x.hz x.atoms x.u_pos.le)
  change Real.log (1+(x.lam * gen x.u x.ζ x.xs-1)) =
    Real.log x.lam + Real.log (gen x.u x.ζ x.xs)
  rw [show 1+(x.lam*gen x.u x.ζ x.xs-1) = x.lam*gen x.u x.ζ x.xs by ring,
    Real.log_mul x.lam_pos.ne' hg.ne']

theorem log_partial_eq : logPartial x.data =
    x.e+x.b*x.e+x.f+(x.b^2*x.e+2*x.b*x.f+x.g-x.e^2/2) := by
  rw [logPartial, logFourth, data_b, data_e, data_f, data_g]

theorem log_scaled : 2*x.e*x.b^4/5 ≤ x.b*(x.L-logPartial x.data) := by
  have hb : x.b < 1 := sub_pos.mp x.lam_pos
  have h := log_bound x.hz x.atoms (le_refl x.b) hb
  change x.b*gap x.b + weight x.b x.b x.e*x.b^4/5 ≤
    x.b*(Real.log (gen (1/(1-x.b)) x.ζ x.xs)-charge x.b x.b x.e x.f x.g) at h
  rw [total_charge] at h
  unfold gap weight at h
  rw [L_formula,log_partial_eq]
  linarith

theorem b_gt (h : 0 < x.data.E) : 0 < x.b := by
  have he : 0 < x.data.e := mul_pos (pow_pos x.data.ha 2) h
  have hu := x.data.e_upper
  rw [data_b] at hu
  nlinarith [x.b_nn]

theorem strict_log (h : 0 < x.data.E) : logPartial x.data < x.L := by
  have hb := x.b_gt h
  have he : 0 < x.e := by
    rw [← data_e]
    exact mul_pos (pow_pos x.data.ha 2) h
  have ht : 0 < x.b*(x.L-logPartial x.data) :=
    (show 0 < 2*x.e*x.b^4/5 by positivity).trans_le x.log_scaled
  exact sub_pos.mp (pos_of_mul_pos_right ht hb.le)

theorem log_nn : 0 ≤ x.L := Real.log_nonneg (by linarith [x.w_nonneg])

theorem vanish {ζ a : ℝ} {xs : List ℝ} (hz : 0 ≤ ζ) (ht : bound a xs)
    (hb : 0 = total ζ xs) : triple ζ xs = 0 ∧ fourth ζ xs = 0 := by
  induction xs with
  | nil =>
    change 0 = ζ at hb
    rw [triple,fourth,← hb]
    norm_num
  | cons t ts ih =>
    have hp := total_nn hz ht.tail
    have h0 := ht.head.1
    rw [total] at hb
    obtain ⟨h3,h4⟩ := ih ht.tail (by linarith)
    rw [fourth,triple,h3,h4,show t = 0 by linarith]
    simp

theorem log_lower : logPartial x.data ≤ x.L := by
  rcases x.b_nn.eq_or_lt with h | h
  · have hp : 2*x.e ≤ x.b^2 := two_pair_le
    have he : x.e = 0 := by nlinarith [x.e_nn]
    obtain ⟨hf,hg⟩ := vanish x.hz x.atoms h
    change x.f = 0 at hf
    change x.g = 0 at hg
    rw [log_partial_eq,hf,hg,he]
    linarith [x.log_nn]
  have hs : 0 ≤ x.b*(x.L-logPartial x.data) :=
    (by have := x.e_nn; positivity : 0 ≤ 2*x.e*x.b^4/5).trans x.log_scaled
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hs h)

end SharpRemainder.Law.State
