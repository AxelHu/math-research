import CutOverlaps.Gibbs

/-! A bounded statistic separates a row from its parent. We use
a linear tilt of the parent's mass table, keeping the linear
normalization correction even when the row has zero entries. -/

noncomputable section
namespace CutOverlaps.Step

private theorem log_gain {s : ℝ} (hs : |s| ≤ 1/2) :
    s - 2*s^2 ≤ Real.log (1+s) := by
  have low := (abs_le.mp hs).1
  have pos : 0 < 1+s := by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos pos)
  rw [le_sub_comm, inv_le_iff_one_le_mul₀ pos]
  nlinarith only [mul_nonneg (sq_nonneg s) (show 0 ≤ 1+2*s by linarith)]

private theorem tilt_atom {w q a b g t : ℝ} (hw : 0 ≤ w) (le : w ≤ q)
    (pa : 0 < a) (pb : 0 < b) (hg : g ∈ Set.Icc 0 1) (ht : |t| ≤ 1/2) :
    w * (t*g-2*t^2) + w - (a/b)*(q*(1+t*g)) ≤
      (w*(bits q - bits b) - w*(bits w - bits a))*Real.log 2 := by
  have sub : |t*g| ≤ |t| := by
    rw [abs_mul,abs_of_nonneg hg.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hg.2
  have tilt : 0 < 1 + t*g := by linarith [(abs_le.mp (sub.trans ht)).1]
  rcases hw.eq_or_lt with e|pw
  · rw [← e] at le ⊢
    simp only [zero_mul,zero_add,sub_self]
    linarith only [mul_nonneg (div_pos pa pb).le (mul_nonneg le tilt.le)]
  have pq := pw.trans_le le
  have h := Real.log_le_sub_one_of_pos (div_pos
    (mul_pos (div_pos pa pb) (mul_pos pq tilt)) pw)
  rw [Real.log_div (by positivity) pw.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_div pa.ne' pb.ne',Real.log_mul pq.ne' tilt.ne'] at h
  have k := mul_le_mul_of_nonneg_right h hw
  rw [sub_mul _ 1,div_mul_cancel₀ _ pw.ne',one_mul] at k
  have sq := sq_le_sq.mpr sub
  have u := mul_le_mul_of_nonneg_left (show t*g-2*t^2 ≤ Real.log (1+t*g) by
    linarith only [log_gain (sub.trans ht),sq]) hw
  unfold bits
  simp only [← sub_div,← mul_div_assoc,div_mul_cancel₀ _ log_two_pos.ne']
  linarith only [k,u]

theorem tilt_sum {I : Type*} (S : Finset I) {w q g : I → ℝ} {a b t : ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (le : ∀ i ∈ S, w i ≤ q i)
    (pa : 0 < a) (pb : 0 < b) (wa : ∑ i ∈ S, w i = a)
    (qb : ∑ i ∈ S, q i = b)
    (hg : ∀ i ∈ S, g i ∈ Set.Icc 0 1) (ht : |t| ≤ 1/2) :
    a * (t * ((∑ i ∈ S, w i*g i) / a - (∑ i ∈ S, q i*g i) / b) - 2*t^2) ≤
      ((∑ i ∈ S, w i*(bits (q i) - bits b)) -
       (∑ i ∈ S, w i*(bits (w i) - bits a))) * Real.log 2 := by
  have h := Finset.sum_le_sum (s := S) fun i hi =>
    tilt_atom (hw i hi) (le i hi) pa pb (hg i hi) ht
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_sub_distrib] at h
  refine le_trans ?_ h
  simp only [mul_sub (w _) _ _,mul_add (q _) _ _,mul_one,
    show ∀ a b : ℝ, a * (t*b) = t*(a*b) by intros; ring,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum,wa,qb]
  exact le_of_eq (by field_simp; ring)

end CutOverlaps.Step
