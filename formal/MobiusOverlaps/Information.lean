import MobiusOverlaps.FiniteTable

/-! Conditional mutual information with natural logarithms.
The comparison distribution is the conditionally independent
coupling of the two marginals. A zero-mass cell contributes zero. -/

noncomputable section
open Real
namespace MobiusOverlaps.Cuts.Table

variable {U V R : Type*} [Fintype U] [Fintype V] [Fintype R] (T : Table U V R)

def independent (x : Atom U V R) : ℝ :=
  T.left x.1 x.2.2 * T.right x.2.1 x.2.2 / T.row x.2.2

def localInfo (x : Atom U V R) := T.mass x * log (T.mass x / T.independent x)

def cmi := ∑ x, T.localInfo x

theorem independent_nonneg (x : Atom U V R) : 0 ≤ T.independent x :=
  div_nonneg (mul_nonneg (T.left_nonneg _ _) (T.right_nonneg _ _)) (T.row_nonneg _)

theorem independent_pos {x : Atom U V R} (h : 0 < T.mass x) : 0 < T.independent x := by
  obtain ⟨u,v,r⟩ := x
  have a := h.trans_le (T.mass_left _ _ _)
  exact div_pos (mul_pos a (h.trans_le (T.mass_right _ _ _))) (a.trans_le (T.left_row _ _))

theorem cancel_le {a b : ℝ} (hb : 0 ≤ b) : a * (b / a) ≤ b := by
  by_cases h : a = 0
  · simpa [h] using hb
  · exact (mul_div_cancel₀ b h).le

theorem independent_sum : ∑ x, T.independent x ≤ 1 := by
  refine le_trans (b := ∑ u, ∑ r, T.left u r) ?_ T.total_left.le
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_le_sum fun r _ => ?_
  simp only [independent,←Finset.sum_div,←Finset.mul_sum,T.row_right]
  by_cases e : T.row r = 0
  · simpa [e] using T.left_nonneg u r
  · exact (mul_div_cancel_right₀ _ e).le

theorem log_form {u : U} {v : V} {r : R} (h : 0 < T.mass (u,v,r)) :
    log (T.mass (u,v,r) / T.independent (u,v,r)) =
      log (T.mass (u,v,r)) + log (T.row r) - log (T.left u r) - log (T.right v r) := by
  have a := h.trans_le (T.mass_left _ _ _)
  have b := h.trans_le (T.mass_right _ _ _)
  have c := a.trans_le (T.left_row _ _)
  rw [log_div h.ne' (T.independent_pos h).ne']
  simp only [independent,log_div (mul_pos a b).ne' c.ne',log_mul a.ne' b.ne']
  ring

theorem local_lower (x : Atom U V R) : T.mass x - T.independent x ≤ T.localInfo x := by
  rcases (T.nonneg x).eq_or_lt with hz|hp
  · simp [localInfo,←hz,T.independent_nonneg]
  have a := T.independent_pos hp
  have b := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos a hp)) hp.le
  rw [log_div a.ne' hp.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne'] at b
  rw [localInfo,log_div hp.ne' a.ne']
  linarith

theorem cmi_nonneg : 0 ≤ T.cmi := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => T.local_lower x)
  rw [Finset.sum_sub_distrib,T.total] at h
  exact (sub_nonneg.mpr T.independent_sum).trans h

end MobiusOverlaps.Cuts.Table
