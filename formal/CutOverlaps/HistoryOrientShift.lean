import CutOverlaps.HistoryOrientLedger

/-! Uniform shift and averaging over the visible prefix and suffix. -/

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

open Shift (env inside slide exceptional)
variable {W : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (τ : Measure W) [IsProbabilityMeasure τ] (f : Y → W → ℂ)

variable [NeZero J]

theorem across (F : ℕ) (δ : ℝ) (le : J ≤ m) :
    F*(δ*J) ≤ J*(∫ s, increment τ (samples f J) m F s ∂env μ ν J) +
      ∫ s, loss (level τ (f s.1.2)) J F δ m ∂env μ ν J := by
  have coin := ((Cylinder.fair_coin J).right (μ.prod ν)).map Prod.fst
  have hs : (J:ℝ)*(∫ s, increment τ (samples f J) m F s ∂env μ ν J) =
      ∫ s, ∑ j, increment τ (samples f J) m F (s.1,j) ∂env μ ν J :=
    coin (fun z j => increment τ (samples f J) m F (z,j))
  rw [hs]
  have total (s : (X × Y) × Fin J) :
      F*(δ*J) ≤ (∑ j, increment τ (samples f J) m F (s.1,j)) +
        loss (level τ (f s.1.2)) J F δ m := by
    simp only [increment,shifted τ f _ le,shifted τ f _ (le.trans (Nat.le_add_right m F))]
    exact low _ F δ le
  have a := integral_mono (μ := env μ ν J) (integrable_const (F*(δ*J)))
    Integrable.of_finite total
  rwa [integral_add Integrable.of_finite Integrable.of_finite,integral_const,
    probReal_univ,one_smul] at a

theorem mean (input : ∀ y, deficit (level τ (f y)) N J δ ≤ ε*N*J)
    (pos : 0 < δ) (live : 0 < F) :
    Mean τ (env μ ν J) (samples f J) N J F δ ε := by
  let q := fun m => ∫ s, loss (level τ (f s.1.2)) J F δ m ∂env μ ν J
  have jp : 0 < J := NeZero.pos _
  have nn (m : ℕ) : 0 ≤ q m :=
    integral_nonneg fun s => Finset.sum_nonneg fun _ _ => le_max_left _ _
  have sum : (∑ m ∈ inside N J F, q m) ≤ F * (ε*N*J) := by
    unfold q
    rw [←integral_finset_sum _ (fun i _ => Integrable.of_finite)]
    have h := integral_mono (μ := env μ ν J) Integrable.of_finite
      (integrable_const (F*(ε*N*J))) (fun s =>
        (loss_bound (level τ (f s.1.2)) N J F δ jp).trans
          (mul_le_mul_of_nonneg_left (input _) (Nat.cast_nonneg _)))
    simpa only [integral_const,probReal_univ,one_smul] using h
  obtain ⟨bad,sub,card,good⟩ := exceptional q pos live jp nn sum
  refine ⟨bad,sub,card,?_⟩
  intro m hm ok
  obtain ⟨early,late,pay⟩ := good m hm ok
  refine ⟨early,late,?_⟩
  have total := across μ ν τ f F δ early
  unfold q at pay
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr jp : (0:ℝ) < J)
  have nf : 0 ≤ δ * F * (J:ℝ) := by positivity
  linarith only [pay,total,nf]

end CutOverlaps.History.Oriented
