import CutOverlaps.HistoryOrientCollect

/-! The number of shifted levels J can be chosen after all
gain constants. No coefficient in the entropy gain depends
on the cardinalities of the finite laws. -/

noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Step.Plane
open DistinctPressure.PacketGain.Clock (Inspect light light_pair light_mass
  light_meas pay_heavy multiplier multiplier_nn split_period)
variable {X Y S : Type}
  [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
  [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
  {N L m k F A u e J : ℕ} {a h η β δ ε c : ℝ}

open PlaneGain (Code pairDelta Fits)
variable (μ : Measure X) [IsProbabilityMeasure μ] (Q : Measure Y) [IsProbabilityMeasure Q]
    (proj : Code) (x : X → GridPoint) (P : Measure S) [IsProbabilityMeasure P]
    (Z : S → Bool → Y → ℂ)

variable (w : S → Y → ℂ) (Z₀ : (S × Bool) → Bool → Y → ℂ)

theorem averaged (pa : 0 < a) (ph : 0 < h) (hd : 0 < δ) (hb : 0 < β)
    (live : 0 < F) (large : 5 ≤ δ/4*F) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ J : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ {S Y : Type} [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
        [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
        (P : Measure S) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
        (w : S → Y → ℂ) (Z : (S × Bool) → Bool → Y → ℂ),
        (∀ s, Frame (w s) (vectors Z s) a h) →
        Mean Q P w N J F δ ε → Averaged Q (P.prod coin) Z N β c := by
  let η := β * Real.log 2 / 8
  have pos : 0 < η := div_pos (mul_pos hb (Real.log_pos (by norm_num))) (by norm_num)
  have pm := period_pos F
  obtain ⟨M⟩ := settings (by positivity : 0 < a*period F^2) (by positivity : 0 < h*2) pos 1
  obtain ⟨A,e,fit⟩ := room_for M ph
  let D := 2 * multiplier 2 F M.gain * ((F+e:ℕ):ℝ)
  have dp : 0 < D := by
    unfold D DistinctPressure.PacketGain.Clock.multiplier
    have := Step.reward_pos one_pos M.gain_pos
    positivity
  refine ⟨η*δ/8,η*(δ/4*F)/D,by positivity,by positivity,?_⟩
  intro J
  filter_upwards [GateGrowth.allowance J F pos hd,Step.Plane.detected.{0} hb (M.K+A+1)]
    with N budget detect
  intro S Y _ _ _ _ _ _ P _ Q _ w Z geom inc X _ _ _ μ _ proj x kept low
  obtain ⟨U,sub,many,det⟩ := detect μ x low
  have earned := collect μ Q proj x P w Z M geom pa ph pos fit large inc budget sub
    (by unfold η; linarith only [many]) det kept
  rw [div_mul_eq_mul_div,div_le_iff₀ dp]
  unfold D
  linarith only [earned]

end CutOverlaps.History.Oriented
