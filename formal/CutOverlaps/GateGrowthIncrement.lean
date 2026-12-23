import CutOverlaps.GateGrowthCollect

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


variable (P : Measure S) [IsProbabilityMeasure P] (Z : S → Bool → Y → ℝ)
    {J : ℕ} {c : ℝ}

theorem allowance (J F : ℕ) (p : 0 < η) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, 4*(η*δ/8)/δ*N + J + F ≤ η*N := by
  obtain ⟨l,h⟩ := exists_nat_gt (((J:ℝ)+F)/(η/2))
  filter_upwards [eventually_ge_atTop l] with N le
  have a := (div_lt_iff₀ (half_pos p)).mp (h.trans_le (Nat.cast_le.mpr le))
  rw [show 4*(η*δ/8)/δ = η/2 by field_simp; ring]
  linarith only [a]

theorem averaged (hd : 0 < δ) (hb : 0 < β) (live : 0 < F) (large : 3 ≤ δ/4*F) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ J : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ {S Y : Type} [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
        [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
        (P : Measure S) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
        (Z : S → Bool → Y → ℝ),
        History.Shift.Mean P Q Z N J F δ ε → Averaged Q P Z N β c := by
  let a := β * Real.log 2 / 4
  have pos : 0 < a := div_pos (mul_pos hb (Real.log_pos (by norm_num))) (by norm_num)
  obtain ⟨M⟩ := Step.margins (period_pos F) one_pos pos 1
  obtain ⟨A,e,fit⟩ := has_room M
  let D := multiplier 1 F M.gain * ((F+e:ℕ):ℝ)
  have dp : 0 < D := by
    unfold D multiplier
    have := Step.reward_pos one_pos (M.gain_pos pos)
    positivity
  refine ⟨a*δ/8,a*(δ/4*F)/D,by positivity,by positivity,?_⟩
  intro J
  filter_upwards [allowance J F pos hd,Step.detected.{0} hb (M.K+A+1)] with N budget detect
  intro S Y _ _ _ _ _ _ P _ Q _ Z inc X _ _ _ μ _ x low
  obtain ⟨U,sub,many,det⟩ := detect μ x low
  have h := collect μ Q x P Z M pos fit large inc budget sub
    (by unfold a; linarith only [many]) det
  rw [div_mul_eq_mul_div,div_le_iff₀ dp]
  unfold D
  linarith only [h]

end CutOverlaps.GateGrowth
