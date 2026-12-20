import MobiusOverlaps.Compensation

/-! Good cells use the original information density. The discarded
cells use only the inequality I(x) ≤ −log Q(U | R). All estimates
are charged to nonnegative terms before summation. -/

noncomputable section
open Real
namespace MobiusOverlaps.Cuts.Table

variable {U V R : Type*} [Fintype U] [Fintype V] [Fintype R]
  (P Q : Table U V R) {D : ℝ}

theorem log_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log a - log b ≤ a / b := by
  rw [←log_div ha.ne' hb.ne']
  exact (log_le_sub_one_of_pos (div_pos ha hb)).trans (sub_le_self _ zero_le_one)

theorem shifted_nonneg (x : Atom U V R) : 0 ≤ P.localInfo x + P.independent x := by
  linarith [P.local_lower x,P.nonneg x]

theorem replace_density (hd : 0 ≤ D) (x : Atom U V R) (h : Q.mass x ≤ D * P.mass x) :
    Q.mass x * log (P.mass x / P.independent x) ≤ D * (P.localInfo x + P.independent x) := by
  rcases le_total (log (P.mass x / P.independent x)) 0 with a|a
  · exact (mul_nonpos_of_nonneg_of_nonpos (Q.nonneg x) a).trans
      (mul_nonneg hd (P.shifted_nonneg x))
  · rw [mul_add,localInfo,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right h a).trans
      (le_add_of_nonneg_right (mul_nonneg hd (P.independent_nonneg x)))

theorem good_cell (hd : 0 ≤ D) (x : Atom U V R) (hq : 0 < Q.mass x)
    (cap : Q.mass x ≤ D * P.mass x) :
    Q.localInfo x ≤ D * (P.localInfo x + P.independent x) +
      D * Q.mass x + D * P.rowCost Q x + P.leftCost Q x + P.rightCost Q x := by
  obtain ⟨u,v,r⟩ := x
  have hp : 0 < P.mass (u,v,r) :=
    pos_of_mul_pos_right (hq.trans_le cap) hd
  have pu := hp.trans_le (P.mass_left _ _ _)
  have pv := hp.trans_le (P.mass_right _ _ _)
  have pr := pu.trans_le (P.left_row _ _)
  have qu := hq.trans_le (Q.mass_left _ _ _)
  have qv := hq.trans_le (Q.mass_right _ _ _)
  have qr := qu.trans_le (Q.left_row _ _)
  have e : log (Q.mass (u,v,r) / Q.independent (u,v,r)) ≤
      log (P.mass (u,v,r) / P.independent (u,v,r)) + D +
      Q.row r / P.row r + P.left u r / Q.left u r + P.right v r / Q.right v r := by
    rw [Q.log_form hq,P.log_form hp]
    have t := (log_sub_le hq hp).trans ((div_le_iff₀ hp).mpr cap)
    linarith only [t,log_sub_le qr pr,log_sub_le pu qu,log_sub_le pv qv]
  refine (mul_le_mul_of_nonneg_left e hq.le).trans ?_
  conv_lhs => simp only [mul_add]
  refine add_le_add (add_le_add (add_le_add (add_le_add
    (P.replace_density Q hd _ cap) (mul_comm _ _).le) ?_) le_rfl) le_rfl
  rw [rowCost,←mul_assoc]
  exact mul_le_mul_of_nonneg_right cap (div_nonneg qr.le pr.le)

theorem discarded_cell [Nonempty U] (x : Atom U V R) (hq : 0 < Q.mass x) :
    Q.localInfo x ≤ Q.tailCost x + Q.mass x * log (width U) := by
  obtain ⟨u,v,r⟩ := x
  have qu := hq.trans_le (Q.mass_left _ _ _)
  have qr := qu.trans_le (Q.left_row _ _)
  have z := width_pos U
  have a := log_sub_le (div_pos qr z) qu
  rw [log_div qr.ne' z.ne'] at a
  rw [localInfo,tailCost,←mul_add]
  apply mul_le_mul_of_nonneg_left _ hq.le
  rw [Q.log_form hq]
  linarith only [a,log_le_log hq (Q.mass_right u v r)]

end MobiusOverlaps.Cuts.Table
