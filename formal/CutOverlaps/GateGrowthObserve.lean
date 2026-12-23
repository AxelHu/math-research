import CutOverlaps.GateGrowthMargins
import CutOverlaps.StepMean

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

def strip (y : Y → ℝ) (k : ℕ) (z : Y) := {p | bin k (y p) = bin k (y z)}

theorem cell (z : X × Y) (k : ℕ) :
    (digitRow X y k).atPoint z = univ ×ˢ strip y k z.2 := by
  ext t
  change bin k (y t.2) = bin k (y z.2) ↔ (t.1 ∈ univ ∧ bin k (y t.2) = bin k (y z.2))
  simp only [mem_univ,true_and]

theorem observable (pe : 0 < η) (fit : room M A e) (le : u ≤ N)
    (level : M.K ≤ N-u) (signal : η ≤ Step.contrast μ x (2^(N-u))) :
    Distinguishes (μ.prod Q) (noise x y N)
      (digitRow X y (u+A)) (digitRow X y (u+A+(F+e))) univ (reading X y)
      (u+A+F) M.gain := by
  intro s _ t ht ps pt i far
  have upper := (row_inspect X y (u+A)).range ht i
  obtain ⟨f,unit,gap⟩ := readable μ x M pe fit le level signal
    (a := y s.2) (b := y t.2) far upper
  let g := fun z : X × Y => f (x z.1 + bin N (y z.2))
  have known : (noise x y N).Known g := fun _ _ h => congrArg f h
  refine ⟨g,known,fun _ => unit _,?_⟩
  have it : Integrable g (μ.prod Q) := Integrable.of_finite
  rw [cell,measureReal_prod_prod,probReal_univ,one_mul] at ps pt
  rw [cell,cell,Step.mean_product it,Step.mean_product it]
  refine Step.mean_gap it.integral_prod_right (Set.to_countable _).measurableSet
    (Set.to_countable _).measurableSet ps pt ?_
  intro a ha b hb
  exact gap (y a) (y b) (Phase.close (by rw [bin_digit, bin_digit]; exact ha))
    (Phase.close (by rw [bin_digit, bin_digit]; exact hb))

end CutOverlaps.GateGrowth
