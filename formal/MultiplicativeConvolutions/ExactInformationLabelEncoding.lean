import MultiplicativeConvolutions.ExactObservationEntropy

/-! Finite injective encodings of stopped labels do not change entropy
or their information against any observation. Unused labels contribute
exactly zero, giving fixed finite alphabets for calendar-varying cuts. -/
noncomputable section
namespace MultiplicativeConvolutions.ExactInformationLabelEncoding

open Set MeasureTheory
open scoped Classical ProbabilityTheory BigOperators
open MultiplicativeConvolutions.ExactObservationEntropy

variable {X A B : Type*} [mx : MeasurableSpace X] [Fintype A] [Fintype B]
  (Q : Measure X)

theorem labelEntropy_comp_injective (M : MeasurableSpace X)
    (W : X→A) (e : A→B) (he : Function.Injective e) :
    labelEntropy (mX:=mx) Q M (e ∘ W)=labelEntropy (mX:=mx) Q M W := by
  letI : MeasurableSpace X := mx
  let T (b : B) := ∫ x,Real.negMulLog (probGiven (mX:=mx) Q M (e ∘ W) b x) ∂Q
  have hZ (b : B) (hb : b∉Finset.univ.image e) : T b=0 := by
    have hE : eventIndicator (e ∘ W) b=(0:X→ℝ) := by
      funext x
      unfold eventIndicator
      apply indicator_of_notMem
      intro hx
      exact hb (Finset.mem_image.mpr ⟨W x,Finset.mem_univ _,hx⟩)
    unfold T probGiven
    simp [hE,Real.negMulLog]
  have hE (a : A) : eventIndicator (e ∘ W) (e a)=eventIndicator W a := by
    unfold eventIndicator
    congr 1
    ext x
    simp only [mem_preimage,mem_singleton_iff,Function.comp_apply,he.eq_iff]
  change (∑ b,T b)=_
  rw [←Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) (fun b _ hb=>hZ b hb),
    Finset.sum_image (fun _ _ _ _ h=>he h)]
  unfold labelEntropy
  apply Finset.sum_congr rfl
  intro a _
  unfold T probGiven
  rw [hE]

theorem labelInformation_comp_injective (M : MeasurableSpace X)
    (W : X→A) (e : A→B) (he : Function.Injective e) :
    labelInformation (mX:=mx) Q M (e ∘ W)=labelInformation (mX:=mx) Q M W := by
  letI : MeasurableSpace X := mx
  unfold labelInformation
  rw [labelEntropy_comp_injective (mx:=mx) Q ⊥ W e he,labelEntropy_comp_injective (mx:=mx) Q M W e he]

end MultiplicativeConvolutions.ExactInformationLabelEncoding
