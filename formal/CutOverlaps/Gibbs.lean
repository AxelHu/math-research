import CutOverlaps.WordCost

/-! Gibbs' inequality in bits with subprobability predictions.
The true masses are unnormalized and zero rows are allowed. -/

noncomputable section
namespace CutOverlaps

theorem gibbs_atom {w a q : ℝ} (hw : 0 ≤ w) (ha : w ≤ a) (hq : 0 ≤ q)
    (support : 0 < w → 0 < q) :
    w * (bits w - bits a) ≤ w * bits q + (a*q-w) / Real.log 2 := by
  have c := log_two_pos
  rcases hw.eq_or_lt with rfl|h
  · simp only [zero_mul,zero_add,sub_zero]
    exact div_nonneg (mul_nonneg ha hq) c.le
  have p := support h
  have e := h.trans_le ha
  have b := Real.log_le_sub_one_of_pos (div_pos (mul_pos e p) h)
  rw [Real.log_div (mul_pos e p).ne' h.ne',Real.log_mul e.ne' p.ne'] at b
  have d := mul_le_mul_of_nonneg_right b h.le
  rw [sub_mul (a*q/w) 1,div_mul_cancel₀ _ h.ne',one_mul] at d
  unfold bits
  field_simp
  linarith only [d]

theorem gibbs_row {I : Type*} (t : Finset I) {w q : I → ℝ} {a : ℝ}
    (hw : ∀ i ∈ t, 0 ≤ w i) (ha : ∑ i ∈ t, w i = a)
    (hq : ∀ i ∈ t, 0 ≤ q i) (one : ∑ i ∈ t, q i ≤ 1)
    (support : ∀ i ∈ t, 0 < w i → 0 < q i) :
    ∑ i ∈ t, w i * (bits (w i) - bits a) ≤ ∑ i ∈ t, w i * bits (q i) := by
  have h : 0 ≤ a := ha ▸ Finset.sum_nonneg hw
  have le : ∀ i ∈ t, w i ≤ a :=
    fun _ hi => (Finset.single_le_sum hw hi).trans_eq ha
  calc
    _ ≤ ∑ i ∈ t, (w i * bits (q i) + (a*q i-w i) / Real.log 2) :=
      Finset.sum_le_sum fun i hi => gibbs_atom (hw i hi) (le i hi) (hq i hi) (support i hi)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,←Finset.sum_div,Finset.sum_sub_distrib,←Finset.mul_sum,ha]
      exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (mul_le_of_le_one_right h one)) log_two_pos.le)

end CutOverlaps
