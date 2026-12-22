import CutOverlaps.GroupGainTable

/-! Conditioning on the visible labels of a product sample amounts
to averaging the entropies with each choice of these labels fixed.
This is also true for laws with zero atoms. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.GroupGain
open Dictionary Cells

variable {S B I : Type*}
  [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S]
  [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
  (P : Measure S) [IsProbabilityMeasure P] (Q : Measure B) [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure P] in
theorem row_cost (f : S × B → I) (s : S) (hs : P.real {s} ≠ 0) :
    (∫ b, score (P.prod Q) univ (label f) (label Prod.fst) (s,b) ∂Q) =
      cost Q (fun b => f (s,b)) := by
  unfold cost Dictionary.price entropy
  rw [setIntegral_univ]
  apply integral_congr_ae
  filter_upwards [positive_cells Q (label (fun b => f (s,b))) univ] with b hb
  specialize hb (mem_univ b)
  rw [univ_inter] at hb
  let D := (label (fun b => f (s,b))).atPoint b
  have cut : (label (Prod.fst : S × B → S)).atPoint (s,b) = {s} ×ˢ (univ : Set B) := by
    ext z
    exact ⟨fun h => ⟨h,mem_univ _⟩,fun h => h.1⟩
  have cell : ((label Prod.fst).pair (label f)).atPoint (s,b) = {s} ×ˢ D := by
    ext ⟨s',b'⟩
    change s' = s ∧ f (s',b') = f (s,b) ↔ s' = s ∧ f (s,b') = f (s,b)
    apply and_congr_right
    rintro rfl
    exact Iff.rfl
  simp only [score,pointCost,cell,cut,pair_unit,blank_at,univ_inter,
    measureReal_prod_prod,probReal_univ,mul_one,bits,Real.log_one]
  change -Real.log (P.real {s} * Q.real D) / Real.log 2 - _ = -Real.log (Q.real D) / _ - _
  rw [Real.log_mul hs hb]
  ring

theorem conditional_cost (f : S × B → I) :
    entropy (P.prod Q) univ (label f) (label Prod.fst) =
      ∫ s, cost Q (fun b => f (s,b)) ∂P := by
  rw [entropy,setIntegral_univ,integral_prod _ Integrable.of_finite]
  apply integral_congr_ae
  filter_upwards [positive_cells P (label id) univ] with s hs
  specialize hs (mem_univ s)
  rw [univ_inter] at hs
  exact row_cost P Q f s hs

end CutOverlaps.GroupGain
