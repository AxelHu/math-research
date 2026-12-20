import SharpRemainder.Logarithm
import SharpRemainder.Orbit

/-! Unconditional one-step theorem for finite atomic lists and arbitrary
diffuse part. No coefficient identities are required as input. -/

noncomputable section
namespace SharpRemainder.Law.State

variable (x : State)

theorem satisfies : Step x.data x.evolve.data x.L x.w where
  mass := by
    rw [data_r, data_r, Data.p, data_a, data_b, data_e]
    exact x.next_r
  leader := by
    rw [data_a, data_a, data_b]
    exact x.next_a
  pair := by
    unfold Q
    rw [data_r,data_e,data_e,data_a,data_b,data_f,data_g]
    exact x.pair_next
  retention := x.next_P
  lower := by rw [data_e,data_f,data_b]; exact x.w_lower
  upper := by rw [data_e,data_b]; exact x.w_upper
  pos := x.w_nonneg
  decrease := x.decrease
  fifth := x.log_lower
  strict := x.strict_log

theorem one_step : potential x.data ≤ x.L + potential x.evolve.data :=
  x.satisfies.potential_le

theorem one_step_strict (h : 0 < pair x.ζ x.xs) :
    potential x.data < x.L + potential x.evolve.data :=
  x.satisfies.potential_lt (div_pos h (pow_pos x.ha _))

end SharpRemainder.Law.State
