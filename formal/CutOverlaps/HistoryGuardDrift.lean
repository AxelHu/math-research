import CutOverlaps.HistoryGuardLinear

/-! Each absolute value sees a scalar displacement at every
prefix, uniformly over all the words in one pool. -/
noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {s : ℝ}
    {u w z : List A} {i j n : ℕ}

variable [Fintype A] (v : AbsoluteValue ℂ ℝ)

theorem log_lin (q : Sim.Frame A) (w : List A) : Real.log (v (lin q w)) =
    ∑ a, (w.count a : ℝ) * Real.log (v (q.a a)) := by
  induction w with
  | nil => simp [lin_nil]
  | cons b w ih =>
    rw [lin_cons,map_mul,Real.log_mul (v.pos (norm_pos_iff.mp (q.size b).1)).ne'
      (v.pos (nonzero q w)).ne',ih]
    simp only [List.count_cons,beq_iff_eq,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    simp [add_comm]

namespace Series
variable (r : Series q s)

def drift := ∑ a, r.p a * Real.log (v (q.a a))

omit [Fintype A] in
theorem frequency (a : A) : 0 ≤ r.p a := by
  by_contra! lo
  obtain ⟨i,bound,hn⟩ := ((r.uniform (-r.p a/2) (by linarith)).and
    (r.go.eventually (eventually_gt_atTop 0))).exists
  obtain ⟨w,hw⟩ := r.live i
  have le := (abs_le.mp (bound w hw _ le_rfl a)).2
  have neg := mul_neg_of_neg_of_pos lo (Nat.cast_pos.mpr hn)
  linarith [Nat.cast_nonneg (α := ℝ) ((w.take (r.n i)).count a)]

theorem close (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ w ∈ r.W i, ∀ j ≤ r.n i,
      |Real.log (v (lin q (w.take j))) - drift v r * j| ≤ ε * r.n i := by
  let B := ∑ a, |Real.log (v (q.a a))|
  have b : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let δ := ε / (B+1)
  have d : 0 < δ := div_pos pos (by positivity)
  have small : δ * B ≤ ε :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) d.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  filter_upwards [r.uniform δ d] with i bound
  intro w hw j hj
  rw [log_lin,drift,Finset.sum_mul,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a, δ * r.n i * |Real.log (v (q.a a))| := by
      apply Finset.sum_le_sum
      intro a _
      rw [mul_right_comm (r.p a),←sub_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right (bound w hw j hj a) (abs_nonneg _)
    _ = δ * B * r.n i := by rw [←Finset.mul_sum,mul_right_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)

theorem total (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ w ∈ r.W i,
      |Real.log (v (lin q w)) - drift v r * r.n i| ≤ ε * r.n i := by
  filter_upwards [close v r ε pos] with i h
  intro w hw
  simpa only [←r.len i w hw,List.take_length] using h w hw _ le_rfl

end Series

end CutOverlaps.History.Sets.Guard
