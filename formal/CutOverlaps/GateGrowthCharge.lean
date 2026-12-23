import CutOverlaps.GateGrowthObserve

noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace CutOverlaps.GateGrowth
open Cells Phase GroupGain DistinctPressure.PacketGain.Clock

variable {X Y S : Type}
    [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
    (μ : Measure X) [IsProbabilityMeasure μ] (Q : Measure Y) [IsProbabilityMeasure Q]
    (x : X → ℤ) (y : Y → ℝ) {N L m k F A u e : ℕ} {η β δ ε : ℝ}

variable (M : Step.Margins (period F) 1 η 1)


theorem charged (pe : 0 < η) (fit : room M A e) (le : u ≤ N)
    (level : M.K ≤ N-u) (signal : η ≤ Step.contrast μ x (2^(N-u))) :
    H Q (u+A+F) y - H Q (u+A) y ≤
      3 + multiplier 1 F M.gain * payment μ Q x y N (u+A) (F+e) := by
  let m := u+A
  let r : (digitRow X y (m+(F+e))).refines (digitRow X y m) :=
    row_monotone y (Nat.le_add_right _ _)
  have test := observable μ Q x y M pe fit le level signal
  have stable := test.stable r (M.gain_pos pe) (min_le_right _ _)
  have few : (μ.prod Q).real
      (DistinctPressure.PacketGain.Clock.light (μ.prod Q) (noise x y N) (digitRow X y m) (digitRow X y (m+(F+e))) M.gain)ᶜ ≤
      payment μ Q x y N m (F+e) / Step.reward 1 M.gain :=
    (le_div_iff₀ (Step.reward_pos one_pos (M.gain_pos pe))).mpr (by
      rw [mul_comm]; exact pay_heavy (μ.prod Q) (noise x y N) r M.gain)
  have read := (row_inspect X y m).nested (row_inspect X y (m+F)) (Nat.le_add_right _ _)
  rw [difference μ Q]
  refine (read.except (μ.prod Q) (show m+F=m+F+0 by omega)
    (light_meas (μ.prod Q) (noise x y N) r M.gain)
    (fun _ _ h => (row_inspect X y m).range h)
    (fun a ha b hb => stable a ⟨mem_univ _,ha⟩ b ⟨mem_univ _,hb⟩)).trans ?_
  apply le_trans (add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right few (by positivity))))
  unfold multiplier m
  exact le_of_eq (by ring)

end CutOverlaps.GateGrowth
