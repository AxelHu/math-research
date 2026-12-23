import CutOverlaps.HistoryShiftAverage
import CutOverlaps.HistoryShiftBad

/-! A uniform choice of shift upgrades a global deficit bound to
fixed short increments outside a controlled exceptional set. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Shift
open Cells Phase
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {N J F c m n u v : ℕ} {δ ε : ℝ}
    {X Y W : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (τ : Measure W) [IsProbabilityMeasure τ]

variable [NeZero J]
theorem mean (Z : Gate.MultiEnv X Y J → Bool → W → ℝ)
    (f : Y → W → unitInterval) (g : X × Fin J → unitInterval → ℝ)
    (control : Controlled g c)
    (eq : ∀ x y j w, Z ((x,y),j) false w - Z ((x,y),j) true w = g (x,j) (f y w))
    (input : ∀ y, Profile.deficit (τ.map (f y)) N J δ ≤ ε*N*J)
    (pos : 0 < δ) (_nn : 0 ≤ ε) (live : 0 < F)
    (room : 2*fee c ≤ δ/4*F) : Mean (env μ ν J) τ Z N J F δ ε := by
  let q := fun m => ∫ s, loss (τ.map (f s.1.2)) J F δ m ∂env μ ν J
  have jp : 0 < J := NeZero.pos _
  have nn (m : ℕ) : 0 ≤ q m :=
    integral_nonneg fun s => Finset.sum_nonneg fun _ _ => Profile.zero_le_gap _ _ _ _
  have sum : (∑ m ∈ inside N J F, q m) ≤ F * (ε*N*J) := by
    unfold q
    rw [←integral_finset_sum _ (fun i _ => Integrable.of_finite)]
    have h := integral_mono (μ := env μ ν J) Integrable.of_finite
      (integrable_const (F*(ε*N*J))) (fun s =>
        (loss_bound (τ.map (f s.1.2)) N J F δ jp).trans
          (mul_le_mul_of_nonneg_left (input _) (Nat.cast_nonneg _)))
    simpa only [integral_const,probReal_univ,one_smul] using h
  obtain ⟨bad,sub,card,good⟩ := exceptional q pos live jp nn sum
  refine ⟨bad,sub,card,?_⟩
  intro m hm ok
  obtain ⟨early,late,pay⟩ := good m hm ok
  refine ⟨early,late,?_⟩
  have total := average μ ν τ Z f g control eq F δ early
  unfold q at pay
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr jp : (0:ℝ) < J)
  linarith only [pay,total,mul_le_mul_of_nonneg_left room (Nat.cast_nonneg J)]

end CutOverlaps.History.Shift
