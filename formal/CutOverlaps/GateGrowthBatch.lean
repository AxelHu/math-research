import CutOverlaps.GateGrowthDouble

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

theorem batch (hb : 0 < β) (hc : 0 < c) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {S Y : Type} [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
        [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
        (P : Measure S) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
        (Z : S → Bool → Y → ℝ),
        Averaged Q P Z N β c →
        (1-3*β)*N ≤ entropy (draw P Q n) univ (GroupGain.level Z n N) (Dictionary.label Prod.fst) := by
  obtain ⟨k,many,large⟩ := schedule hb hc
  refine ⟨2^k,by positivity,?_⟩
  filter_upwards [large] with N ok
  intro S Y _ _ _ _ _ _ P _ Q _ Z inc
  let r := entry N Z
  have h := GroupGain.iterate (Nat.cast_nonneg N) hb hc ok.1 many
    (GroupGain.rate_nonneg (P.prod coin) Q r 1) (GroupGain.rate_mono (P.prod coin) Q r)
    (fun n hn => doubling Q P Z inc hb.le hc.le hn)
  have b := rounded_rate P Q Z (n := 2^k) (by positivity) N
  exact le_trans (by linarith only [ok.2] :
    (1-3*β)*N ≤ (1-2*β)*N - GroupGain.loss (2^k)) (sub_le_iff_le_add.mpr (h.trans b))

theorem lower (hd : 0 < δ) (p : 0 < η) (live : 0 < F) (large : 3 ≤ δ/4*F) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n : ℕ, 0 < n ∧ ∀ J : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ {S Y : Type} [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
        [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
        (P : Measure S) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
        (Z : S → Bool → Y → ℝ),
        History.Shift.Mean P Q Z N J F δ ε →
        (1-η/2)*N ≤ entropy (draw P Q n) univ (GroupGain.level Z n N) (Dictionary.label Prod.fst) := by
  have pos : 0 < η/6 := by positivity
  obtain ⟨ε,c,pe,pc,inc⟩ := averaged hd pos live large
  obtain ⟨n,pn,out⟩ := batch pos pc
  refine ⟨ε,pe,n,pn,?_⟩
  intro J
  filter_upwards [inc J,out] with N good read
  intro S Y _ _ _ _ _ _ P _ Q _ Z h
  rw [show η/2=3*(η/6) by ring]
  exact read P Q Z (good P Q Z h)

end CutOverlaps.GateGrowth
