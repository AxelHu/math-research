import CutOverlaps.PacketGainAngleCards

/-! Choice of exponents for a given entropy recovery fraction.
The candidate exponent is independent of the later distortion,
length and marker constants. -/

noncomputable section
open Set MeasureTheory CutOverlaps Filter
namespace DistinctPressure.PacketGain.Probe
open Cells Decision Angles Components Phase Grid

variable {N B V R K : ℕ} {ε θ α β κ η C T : ℝ}

structure Accuracy (ε θ : ℝ) where
  β : ℝ
  α : ℝ
  κ : ℝ
  η : ℝ
  loss : ∀ r : ℝ, 1 ≤ r → Small β (allowance r) ε
  positive : 0 < α
  room : 0 < κ
  margin : 0 < 1-α-θ-4*κ
  entropy : 0 < η
  share : 3*η ≤ β/2 * α

theorem accuracy (pos : 0 < ε) (atMost : ε ≤ 1) (thin : θ < 1) :
    Nonempty (Accuracy ε θ) := by
  obtain ⟨β,loss⟩ := small_parameter pos atMost
  have live := (loss 1 le_rfl).pos
  have gap := sub_pos.mpr thin
  refine ⟨β,(1-θ)/3,(1-θ)/12,β*((1-θ)/3)/8,loss,by positivity,
    by positivity,by linarith only [thin],by positivity,?_⟩
  linarith only [mul_pos live gap]

namespace Accuracy
variable (a : Accuracy ε θ)

theorem beta : 0 < a.β := (a.loss 1 le_rfl).pos

theorem budget (room : 1 ≤ a.η*N) :
    (1+a.η)*N + 1 - a.β/2*((1+a.η)*N-(1-a.α)*N) ≤ (1-a.η)*N := by
  have paid := mul_le_mul_of_nonneg_right a.share (Nat.cast_nonneg (α := ℝ) N)
  have extra := mul_nonneg (mul_nonneg a.beta.le a.entropy.le) (Nat.cast_nonneg (α := ℝ) N)
  linarith only [paid,extra,room]

theorem height (large : 0 < N) :
    (1-a.α)*N < (1+a.η)*N :=
  mul_lt_mul_of_pos_right
    (by linarith only [a.positive,a.entropy]) (Nat.cast_pos.mpr large)

theorem gate_bound (C T : ℝ) (pc : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ v : ℕ, (v:ℝ) ≤ T*n →
      (4*C+2*v+3) * tolerance (a.η*n) ≤ 1 := by
  filter_upwards [polynomial_payment a.entropy (4*C+2*T+3) 1,eventually_ge_atTop 1]
    with n paid positive
  intro v high
  rw [pow_one] at paid
  have one : (1:ℝ) ≤ n := by exact_mod_cast positive
  exact (mul_le_mul_of_nonneg_right
    (show 4*C+2*v+3 ≤ (4*C+2*T+3)*n by
      linarith only [high,one,mul_le_mul_of_nonneg_left one pc])
        (tolerance_pos _).le).trans paid

end Accuracy
end DistinctPressure.PacketGain.Probe
