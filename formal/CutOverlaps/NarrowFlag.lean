import CutOverlaps.NarrowRoots

/-! Revealing a binary event on a finite subpopulation.
All quantities are weighted by the mass of the event,
so no branch requires a positive-probability convention. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Dictionary.Narrow
open Cells

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]

def test (A : Set Ω) := flag A (Set.toFinite A).measurableSet

variable (μ : Measure Ω) [IsFiniteMeasure μ] (X Y : Cells Ω)

omit [IsFiniteMeasure μ] in
theorem restrict (C A : Set Ω) :
    entropy (μ.restrict C) A X Y = entropy μ (C ∩ A) X Y := by
  rw [entropy,entropy,Measure.restrict_restrict (Set.toFinite A).measurableSet,inter_comm A C]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have read (P : Cells Ω) :
      pointCost (μ.restrict C) A P x = pointCost μ (C ∩ A) P x := by
    rw [pointCost,pointCost,measureReal_def,measureReal_def,
      Measure.restrict_apply (Set.toFinite _).measurableSet,
      inter_comm _ C,inter_assoc]
  rw [score,score,read,read]

theorem cheap (C A : Set Ω) :
    entropy μ C (test A) Y ≤ Bill.mass μ C := by
  have h := binary_bound (μ.restrict C) (test A) Y (flag_size _)
  rw [restrict,inter_univ,measureReal_def,Measure.restrict_apply MeasurableSet.univ,
    univ_inter] at h
  exact h

theorem split (C A : Set Ω) :
    entropy μ C X Y ≤ entropy μ (C ∩ A) X Y + entropy μ (C ∩ Aᶜ) X Y +
      entropy μ C (test A) Y := by
  have h := flag_split (μ.restrict C) (Set.toFinite A).measurableSet X Y
  rw [restrict,restrict,restrict,inter_univ] at h
  have z := entropy_nonneg μ (Set.toFinite C).measurableSet (test A) (Y.pair X)
  have e := balance μ C X Y (test A)
  rw [show entropy μ C X (Y.pair (test A)) = _ from h] at e
  linarith only [e,z]

theorem join {C A : Set Ω} {K : Bill Ω} {r : ℝ}
    (cut : entropy μ C (test A) Y ≤ r)
    (left : entropy μ (C ∩ A) X Y ≤ K (C ∩ A))
    (right : entropy μ (C ∩ Aᶜ) X Y ≤ K (C ∩ Aᶜ)) :
    entropy μ C X Y ≤ K C + r :=
  (split μ X Y C A).trans (add_le_add ((add_le_add left right).trans (K.join C A)) cut)

end CutOverlaps.Dictionary.Narrow
