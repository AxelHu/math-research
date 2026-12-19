import MultiplicativeConvolutions.FiniteInformationTwoLists
import MultiplicativeConvolutions.ActualGridEntropyComparison

/-! Grid entropy is stable under a bounded perturbation in grid units,
including heterogeneous rounding radii and almost-sure bounds. This
compares a stopped center label with the full original code label. -/
noncomputable section
namespace MultiplicativeConvolutions.NearbyVectorGridInformation

open Filter MeasureTheory Set
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ShiftedGridEntropySuperadditivity
open MultiplicativeConvolutions.ActualGridEntropyComparison
open MultiplicativeConvolutions.ShiftedGridCoarseLists
open MultiplicativeConvolutions.CalendarGridList
open MultiplicativeConvolutions.FiniteInformationTwoLists
open MultiplicativeConvolutions.StoppedPrefixGridInformation
open scoped Classical BigOperators

variable {X I : Type*} [MeasurableSpace X] [Fintype I]

theorem nearby_grid_information_bound {W : Type*} [MeasurableSpace W] [MeasurableSingletonClass W] [Fintype W]
    (Q : Measure X) [IsProbabilityMeasure Q] (w : X→W) (hw : Measurable w)
    (F G : X→I→ℝ) (hF : Measurable F) (hG : Measurable G) (D K L : ℕ)
    (hD : ∀ᵐ x ∂Q,∀ i,|F x i-G x i|≤D)
    (hK : ∀ᵐ x ∂Q,∀ i,-(K:ℝ)≤F x i ∧ F x i≤(K:ℝ))
    (hL : ∀ᵐ x ∂Q,∀ i,-(L:ℝ)≤G x i ∧ G x i≤(L:ℝ)) :
    |finiteInformation Q w (floorWord K ∘ F)-finiteInformation Q w (floorWord L ∘ G)|≤
      2*Real.log ((2*(D+1)+1)^(Fintype.card I):ℕ) := by
  let f := floorWord K ∘ F
  let g := floorWord L ∘ G
  let S (a : GridWord I K) := pullList L (candidates (D+1) (integerWord a))
  let T (a : GridWord I L) := pullList K (candidates (D+1) (integerWord a))
  have hf : Measurable f := (measurable_floorWord _).comp hF
  have hg : Measurable g := (measurable_floorWord _).comp hG
  have hS : ∀ᵐ x ∂Q,g x∈S (f x) := by
    filter_upwards [hD,hK,hL] with x hd hk hl
    apply pullList_mem.mpr
    have h := gridIndex_mem_candidates 1 (G x) (F x) D
      (fun i=>by simpa only [one_mul,abs_sub_comm] using hd i)
    have hF' : integerWord (f x)=gridIndex 1 (F x) := by
      funext i
      simpa only [f,Function.comp_apply,integerWord,gridIndex,one_mul] using clipped_grid_matches K _ hk i
    have hG' : integerWord (g x)=gridIndex 1 (G x) := by
      funext i
      simpa only [g,Function.comp_apply,integerWord,gridIndex,one_mul] using clipped_grid_matches L _ hl i
    rwa [hF',hG']
  have hT : ∀ᵐ x ∂Q,f x∈T (g x) := by
    filter_upwards [hD,hK,hL] with x hd hk hl
    apply pullList_mem.mpr
    have h := gridIndex_mem_candidates 1 (F x) (G x) D
      (fun i=>by simpa only [one_mul] using hd i)
    have hF' : integerWord (f x)=gridIndex 1 (F x) := by
      funext i
      simpa only [f,Function.comp_apply,integerWord,gridIndex,one_mul] using clipped_grid_matches K _ hk i
    have hG' : integerWord (g x)=gridIndex 1 (G x) := by
      funext i
      simpa only [g,Function.comp_apply,integerWord,gridIndex,one_mul] using clipped_grid_matches L _ hl i
    rwa [hF',hG']
  exact finiteInformation_two_lists Q w f g hw hf hg S T hS hT
    (fun a=>(pullList_card _ _).trans (by rw [candidates_card]))
    (fun b=>(pullList_card _ _).trans (by rw [candidates_card]))

end MultiplicativeConvolutions.NearbyVectorGridInformation
