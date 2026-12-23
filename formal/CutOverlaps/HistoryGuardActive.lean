import CutOverlaps.HistoryGuardTwoSides

/-! For every active absolute value, all normalized collisions
eventually lie an arbitrarily short distance from zero. -/
noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {s : ℝ}
    {u w z : List A} {i j n : ℕ}

variable [Fintype A] (v : AbsoluteValue ℂ ℝ)

namespace Series
variable (r : Series q s)

theorem tag_cap (t : ℝ) (z : List A) (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ i in atTop, |Real.log (v (r.bundle t z i).T)| ≤ ε * r.n i := by
  filter_upwards [(r.top.const_mul_atTop pos).eventually
    (eventually_ge_atTop |Real.log (v (lin q z))|)] with i high
  change |Real.log (v (lin q (r.tag t z i)))| ≤ _
  rcases r.either t z i with h | h
  · rw [h]
    exact high
  rw [h,lin_nil,map_one,Real.log_one,abs_zero]
  exact mul_nonneg pos.le (Nat.cast_nonneg _)

theorem contract {t : ℝ} (ht : 0 < t) (z : List A)
    (sign : (drift v r ≤ 0 ∧ bias v r t < 0) ∨ (0 ≤ drift v r ∧ 0 < bias v r t)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in atTop, ∀ w ∈ r.W i, ∀ u ∈ r.W i,
      (r.bundle t z i).clash w u → v ((r.bundle t z i).gap w u) ≤ Real.exp (-(ε*r.n i)) := by
  have nz : bias v r t ≠ 0 := sign.elim (fun h => h.2.ne) (fun h => h.2.ne')
  let ε := |bias v r t|/7
  have pos : 0 < ε := div_pos (abs_pos.mpr nz) (by norm_num)
  refine ⟨ε,pos,?_⟩
  filter_upwards [total v r ε pos,pad_close v r ht ε pos,tag_cap v r t z ε pos,
    r.differences v ε pos,(r.top.const_mul_atTop pos).eventually
      (eventually_ge_atTop 1)] with i lp gp tp diff big
  have e := abs_le.mp (lp _ (r.live i).choose_spec)
  change _ ≤ Real.log (v (r.bundle t z i).L) - _ ∧ Real.log (v (r.bundle t z i).L) - _ ≤ _ at e
  have g := abs_le.mp gp
  change _ ≤ Real.log (v (r.bundle t z i).G) - _ ∧ Real.log (v (r.bundle t z i).G) - _ ≤ _ at g
  intro w hw u hu clash
  rcases sign with ⟨lo,less⟩ | ⟨hi,more⟩
  · have neg : bias v r t = -(7*ε) := by unfold ε; rw [abs_of_neg less]; ring
    have a := mul_nonpos_of_nonpos_of_nonneg lo (Nat.cast_nonneg (α := ℝ) (r.n i))
    rw [neg] at g
    simp only [max_eq_left lo,zero_add] at diff
    exact (r.bundle t z i).backward v big (by linarith) (by linarith)
      (abs_le.mp tp).2 diff clash
  have eq : bias v r t = 7*ε := by unfold ε; rw [abs_of_pos more]; ring
  rw [eq] at g
  have du := diff w hw u hu
  rw [max_eq_right hi,add_mul] at du
  exact (r.bundle t z i).forward v (d := drift v r * r.n i) big (by linarith)
    (by linarith) du

theorem active (h : ∃ a, v (q.a a) ≠ 1) (z : List A) (B : ℝ) (p : 0 < B) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop, ∀ w ∈ r.W i, ∀ u ∈ r.W i,
      (r.bundle t z i).clash w u → v ((r.bundle t z i).gap w u) ≤ B := by
  filter_upwards [orientation v r h,self_mem_nhdsWithin] with t orient ht
  obtain ⟨ε,pos,event⟩ := contract v r ht z orient
  filter_upwards [event,(r.top.const_mul_atTop pos).eventually
    (eventually_ge_atTop (-Real.log B))] with i bound high
  intro w hw u hu clash
  apply (bound w hw u hu clash).trans
  exact (Real.exp_le_exp.mpr (neg_le.mp high)).trans_eq (Real.exp_log p)

end Series

end CutOverlaps.History.Sets.Guard
