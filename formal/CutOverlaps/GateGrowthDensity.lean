import CutOverlaps.GateGrowthMargins
import CutOverlaps.StepDetection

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


theorem dense (U bad : Finset ℕ) (many : 2*η*N ≤ U.card)
    (sub : U ⊆ Finset.range (N+1)) (roomy : ∀ u ∈ U, A+1 ≤ N-u)
    (few : (bad.card:ℝ) ≤ η*N) :
    ∃ E : Finset ℕ, E ⊆ Finset.range N ∧ η*N ≤ E.card ∧
      ∀ m ∈ E, m ∉ bad ∧ ∃ u ∈ U, m = u+A := by
  let V := U.image (·+A)
  have size : V.card = U.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)
  refine ⟨V \ bad,?_,?_,?_⟩
  · intro m hm
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hm).1
    have := roomy u hu
    have := Finset.mem_range.mp (sub hu)
    exact Finset.mem_range.mpr (by omega)
  · have c : U.card ≤ (V \ bad).card + bad.card := by
      rw [←size]
      exact (Finset.card_le_card (show V ⊆ V \ bad ∪ bad from
        fun i hi => Finset.mem_union.mpr (or_iff_not_imp_right.mpr
          fun h => Finset.mem_sdiff.mpr ⟨hi,h⟩))).trans (Finset.card_union_le _ _)
    have real : (U.card:ℝ) ≤ (V \ bad).card + (bad.card:ℝ) := by exact_mod_cast c
    linarith only [real,few,many]
  · intro m hm
    obtain ⟨h,k⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨u,hu,e⟩ := Finset.mem_image.mp h
    exact ⟨k,u,hu,e.symm⟩

end CutOverlaps.GateGrowth
