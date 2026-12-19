import MultiplicativeConvolutions.NearbyVectorGridEntropy
import MultiplicativeConvolutions.UnitPrefixCenterEntropy

/-! An arbitrary finite projection of a probabilistic path transports
its exact, unclipped natural-grid report to the original clipped
observation, paying a constant for a bounded spatial error. -/
noncomputable section
namespace MultiplicativeConvolutions.FixedPrefixGridTransport
open MeasureTheory Set Filter
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.NearbyVectorGridEntropy
open MultiplicativeConvolutions.UnitPrefixCenterEntropy
open MultiplicativeConvolutions.FiniteReportEntropy
open MultiplicativeConvolutions.ShiftedGridCoarseLists
open scoped Classical
variable {Z W I : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSingletonClass W] [Fintype W] [Fintype I]
theorem close_prefix_grid (Q : Measure Z) [IsProbabilityMeasure Q] (pre : Z→W) (hm : Measurable pre)
    (X : Z→I→ℝ) (Y : W→I→ℝ) (hX : Measurable X) (r : ℝ) (D K : ℕ)
    (hD : ∀ z i,|r*X z i-r*Y (pre z) i|≤D)
    (hK : ∀ z i,|r*X z i|≤K) (hL : ∀ w i,|r*Y w i|≤K) :
    |obsEntropy Q (fun z=>floorWord K (fun i=>r*X z i))-
      H (fun w=>(Q.map pre).real {w}) (fun w=>shiftedIndex r 0 (Y w))|≤Real.log ((2*(D+1)+1)^(Fintype.card I):ℕ) := by
  let F (z : Z) (i : I) := r*X z i
  let G (w : W) (i : I) := r*Y w i
  let L (w : W) := floorWord K (G w)
  have hF : Measurable F := measurable_pi_lambda _ fun i=>measurable_const.mul ((measurable_pi_apply i).comp hX)
  have hG : Measurable G := measurable_of_countable _
  have hL' : Measurable L := measurable_of_countable _
  have h := nearby_grid_entropy_bound Q F (G ∘ pre) hF (hG.comp hm) D K K
    (Eventually.of_forall hD) (Eventually.of_forall fun z i=>abs_le.mp (hK z i))
    (Eventually.of_forall fun z i=>abs_le.mp (hL (pre z) i))
  let R := Q.map pre
  haveI : IsProbabilityMeasure R := Measure.isProbabilityMeasure_map hm.aemeasurable
  have he : obsEntropy Q (L ∘ pre)=obsEntropy R L := by
    unfold obsEntropy
    congr 1;funext a
    unfold obsWeight
    rw [show R=Q.map pre from rfl,Measure.map_apply hm (hL' (measurableSet_singleton _))]
    rfl
  have hc (w i) : (L w i).val=shiftedIndex r 0 (Y w) i := by
    simpa only [L,G,shiftedIndex,Pi.zero_apply,add_zero] using clipped_grid_matches K (G w) (fun j=>abs_le.mp (hL w j)) i
  have hr := H_fibers (fun w=>R.real {w}) L (fun w=>shiftedIndex r 0 (Y w)) (fun w w'=>by
    constructor
    · intro h;exact funext fun i=>(hc w i).symm.trans ((congrArg Subtype.val (congrFun h i)).trans (hc w' i))
    · intro h;exact funext fun i=>Subtype.ext ((hc w i).trans ((congrFun h i).trans (hc w' i).symm)))
  change |obsEntropy Q (floorWord K ∘ F)-obsEntropy Q (L ∘ pre)|≤_ at h
  have hRL : obsEntropy R L=H (fun w=>R.real {w}) (fun w=>shiftedIndex r 0 (Y w)) :=
    (report_eq_obsEntropy R L).symm.trans hr
  rw [he,hRL] at h
  exact h
end MultiplicativeConvolutions.FixedPrefixGridTransport
