import CutOverlaps.HistoryOrientDouble

/-! Apply the entropy iteration with the gain averaged over
the independent scale, orientation, outer and inner words. -/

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

open PlaneGain (vectorEntry slope planeLevel round_batch tower increasing)

theorem batch {δ c : ℝ} (hd : 0 < δ) (hc : 0 < c) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ L : ℕ in atTop,
      ∀ {A : Type} {B : Type}
        [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
        [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]
        (P : Measure A) [IsProbabilityMeasure P] (Q : Measure B) [IsProbabilityMeasure Q]
        (Z : A → Bool → B → ℂ),
      Averaged Q P Z L δ c →
      (2-3*δ)*L ≤ entropy (markedDraw P Q coin n) univ (planeLevel Z n L) (Dictionary.label Prod.fst) := by
  have d := half_pos hc
  obtain ⟨k,many,large⟩ := schedule (half_pos hd) d
  refine ⟨2^k,by positivity,?_⟩
  filter_upwards [large] with L hL
  intro A B _ _ _ _ _ _ P _ Q _ Z inc
  let r := vectorEntry L Z
  let t := slope (P.prod coin) Q r
  have nn : 0 ≤ t 1 := integral_nonneg fun _ => cost_nonneg _ _
  have mono : Monotone (fun n => t n/2) := fun _ _ le =>
    div_le_div_of_nonneg_right (increasing (P.prod coin) Q r le) (by norm_num)
  have h := GroupGain.iterate (Nat.cast_nonneg L) (half_pos hd) d hL.1 many
    (div_nonneg nn (by norm_num : (0 : ℝ) ≤ 2)) mono
    (fun n hn => doubling Q P Z inc hd.le hc.le hn)
  have b : t (2^k) ≤ _ := round_batch P Q coin Z (n := 2^k) (by positivity) L
  linarith only [hL.2,h,b]

theorem lower (pa : 0 < a) (ph : 0 < h) (hd : 0 < δ) (p : 0 < η)
    (live : 0 < F) (large : 5 ≤ δ/4*F) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n : ℕ, 0 < n ∧ ∀ J : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ {S Y : Type} [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
        [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
        (P : Measure S) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
        (w : S → Y → ℂ) (Z : (S × Bool) → Bool → Y → ℂ),
        (∀ s, Frame (w s) (vectors Z s) a h) →
        Mean Q P w N J F δ ε →
        (2-η/2)*N ≤ entropy (markedDraw (P.prod coin) Q coin n) univ
          (planeLevel Z n N) (Dictionary.label Prod.fst) := by
  have pos : 0 < η/6 := by positivity
  obtain ⟨ε,c,pe,pc,inc⟩ := averaged pa ph hd pos live large
  obtain ⟨n,pn,out⟩ := batch pos pc
  refine ⟨ε,pe,n,pn,?_⟩
  intro J
  filter_upwards [inc J,out] with N good read
  intro S Y _ _ _ _ _ _ P _ Q _ w Z geom h
  rw [show η/2=3*(η/6) by ring]
  exact read (P.prod coin) Q Z (good P Q w Z geom h)

end CutOverlaps.History.Oriented
