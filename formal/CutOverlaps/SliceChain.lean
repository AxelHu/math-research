import CutOverlaps.CappedRate

/-! Localize the chain rule to an arbitrary event, with
unnormalized entropies. This allows the event to select grid
cells of exceptionally low information at the very end. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {B : Set Ω}

theorem slice_chain (mB : MeasurableSet B) (P Q R : Cells Ω) :
    entropy μ B (P.pair Q) R = entropy μ B P R + entropy μ B Q (R.pair P) := by
  unfold entropy
  rw [←integral_add (score_integrable _ _ _ _).integrableOn
    (score_integrable _ _ _ _).integrableOn]
  refine setIntegral_congr_fun mB fun x _ => ?_
  simp only [score,pair_assoc]
  ring

theorem slice_le (mB : MeasurableSet B) (X Q : Cells Ω) :
    entropy μ B X Q ≤ entropy μ univ X Q := by
  have sub := predict μ mB MeasurableSet.univ (subset_univ _) X
    (show Q.refines Q from fun _ => Subset.rfl)
  have other := predict μ mB.compl MeasurableSet.univ (subset_univ _) X
    (show Q.refines Q from fun _ => Subset.rfl)
  have h := (entropy_nonneg μ mB.compl X Q).trans other
  refine sub.trans ((le_add_of_nonneg_right h).trans_eq ?_)
  rw [integral_add_compl mB (score_integrable _ _ _ _),entropy,setIntegral_univ]

theorem slice_predict (mB : MeasurableSet B) (X Q R : Cells Ω) :
    entropy μ B X Q ≤ (∫ x in B, score μ univ X R x ∂μ) + entropy μ univ R Q := by
  have predictR := predict μ mB MeasurableSet.univ (subset_univ _) X (Q.snd R)
  have pricing := slice_le μ mB R Q
  have nn := entropy_nonneg μ mB R (Q.pair X)
  linarith only [balance μ B X Q R,predictR,pricing,nn]

theorem split_loss [IsProbabilityMeasure μ] (mB : MeasurableSet B) (X R : Cells Ω) :
    entropy μ univ X R ≤ entropy μ B X R + entropy μ Bᶜ X R + 1 := by
  have r := reveal μ mB X R (R.pair X) (R.fst X) (R.snd X)
  have upper := binary_bound μ _ R (flag_size mB)
  rw [probReal_univ] at upper
  have nn := entropy_nonneg μ MeasurableSet.univ (flag B mB) (R.pair X)
  linarith only [r,upper,nn]

end CutOverlaps.Cells
