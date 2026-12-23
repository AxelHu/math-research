import CutOverlaps.SegmentPropagation
import CutOverlaps.HistoryJetDyadic

/-! Propagation from an interval whose length is allowed to
shrink. The cost is linear in the binary logarithm of the
reciprocal length, including for translated intervals. -/

noncomputable section
open Set Metric Filter Topology CutOverlaps
open CutOverlaps.Components CutOverlaps.Phase CutOverlaps.Zeros CutOverlaps.Segment
open scoped Classical
namespace DistinctPressure.PacketGain.Guarding

variable {U V : Set ℂ}

private theorem sample_cost {r : ℝ} (pos : 0 < r) :
    ∃ L : ℕ, ∀ d : ℕ, ∃ δ ∈ Ioc (0:ℝ) r, δ ≤ period d ∧ cost δ ≤ (2:ℝ)^(L+d) := by
  obtain ⟨L,hL⟩ := to_dyadic (max (cost r) (2 * Real.exp 1))
  refine ⟨L,fun d => ?_⟩
  rcases le_total r (period d) with h|h
  · exact ⟨r,⟨pos,le_rfl⟩,h,((le_max_left _ _).trans hL).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))⟩
  refine ⟨period d,⟨period_pos _,h⟩,le_rfl,?_⟩
  rw [Segment.cost,period,tolerance_nat,one_div,inv_pow,div_inv_eq_mul,pow_add,mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hL) (by positivity)

private theorem rank_cost (L d a b : ℕ) :
    (2*(L+d)+5)*a*(b+1)+1 ≤ ((2*L+7)*a*(b+1)+1)*(d+1) := by
  have base : 2*(L+d)+5 ≤ (2*L+7)*(d+1) := by nlinarith
  apply (Nat.add_le_add_right
    (Nat.mul_le_mul_right (b+1) (Nat.mul_le_mul_right a base)) 1).trans
  nlinarith

theorem varying (compact : IsCompact U) (conn : IsPreconnected U)
    (live : U.Nonempty) (room : U ⊆ interior V) (b : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ d n : ℕ, 0 < n → ∀ u : ℝ, (u:ℂ) ∈ U →
      ∀ F : ℂ → ℂ, Bounded V F ((2:ℝ)^b) →
      (∀ t ∈ Icc u (u+period d), ‖F t‖ ≤ period (K*(d+1)*n)) →
      ∀ z ∈ U, ‖F z‖ ≤ period n := by
  obtain ⟨r,a,Y,data⟩ := layout compact conn live room
  obtain ⟨L,price⟩ := sample_cost data.radius
  refine ⟨(2*L+7)*a*(b+1)+1,by omega,?_⟩
  intro d n positive u center F bound small z hz
  obtain ⟨δ,seg,size,bill⟩ := price d
  by_contra! large
  have rank := initial_rank b positive large
  have pos := Nat.mul_pos (Nat.succ_pos b) positive
  have seed : Peak F ((2:ℝ)^b) r z ((b+1)*n) :=
    ⟨z,mem_closedBall_self data.radius.le,rank⟩
  have peak := (data.transfer _ hz _ center).forward _ _ bound _ pos seed
  obtain ⟨t,ht,high⟩ := real_peak data.radius data.small (data.room _ center) bound
    (Nat.mul_pos data.cost pos) peak seg bill
  let C := (2*(L+d)+5)*a*(b+1)
  have one : 1 ≤ (2:ℝ)^(C*n) * ‖F t‖ := by
    unfold C
    rw [mul_assoc,mul_assoc]
    exact (one_le_pow₀ (by norm_num)).trans high
  have tiny := small t ⟨ht.1,ht.2.trans (add_le_add_right size _)⟩
  exact excessive positive one (tiny.trans (History.Jet.anti
    (Nat.mul_le_mul_right n (rank_cost L d a b))))

end DistinctPressure.PacketGain.Guarding
