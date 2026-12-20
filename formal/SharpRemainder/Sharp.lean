import SharpRemainder.Summability

/-! Vanishing of the complete corrected potential on the actual orbit. -/

noncomputable section
namespace SharpRemainder.Law.State

open Filter Topology
variable (x : State)

theorem first_small : 2*x.data.A ≤ x.b := by
  have h := Step.first_id x.data
  rw [data_b,data_a,Data.P,data_H,data_a] at h
  linarith [mul_le_mul_of_nonneg_left x.H_le x.ha.le]

theorem potential_bound : 0 ≤ potential x.data ∧ potential x.data ≤ x.b := by
  have ha := x.ha
  have hb := x.b_nn
  have hf := x.data.A_nonneg
  have hp := x.first_small
  have hr := x.r_le
  have hx : x.a ≤ 1 := by unfold r at hr; linarith
  have he : 2*x.e ≤ x.b^2 := two_pair_le
  have he' : x.b^2 ≤ x.b := by nlinarith [x.b_lt]
  have hm : x.r^2 ≤ 1 := by nlinarith [show 0 ≤ x.r from add_nonneg ha.le hb]
  unfold potential Data.B
  rw [data_b,data_e,data_a,data_r]
  constructor
  · linarith [x.e_nn, mul_nonneg hf (show 0 ≤ x.b-x.a+2*x.data.A+1 by linarith),
      mul_nonneg (sq_nonneg x.r) hf]
  · linarith [mul_le_mul_of_nonneg_left
      (show x.b-x.a+2*x.data.A ≤ 2 by linarith [x.b_lt]) hf, mul_le_mul_of_nonneg_right hm hf]

theorem potential_end : Tendsto (fun n => potential (x.run n).data) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds x.vanishing
    (fun n => (x.run n).potential_bound.1) (fun n => (x.run n).potential_bound.2)

theorem sharp (h : 0 < pair x.ζ x.xs) :
    11/54 * x.r^2 * x.data.A < x.S-x.data.A-x.data.B := by
  have h0 : 0 < x.data.E := div_pos h (pow_pos x.ha _)
  have hp := lower (x := fun n => (x.run n).data) (L := fun n => (x.run n).L)
    (w := fun n => (x.run n).w) (fun n => (x.run n).satisfies)
    h0 x.log_summable.hasSum x.potential_end
  rw [← x.data_r]
  exact hp

end SharpRemainder.Law.State
