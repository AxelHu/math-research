import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Use a lower estimate on good observations and a mean upper
estimate to bound the high tail, accounting for the exceptional set. -/
noncomputable section
namespace MultiplicativeConvolutions.OneSidedMeanTail

open Set Filter MeasureTheory
open scoped Classical

variable {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]

theorem upper_tail_with_lower_floor (F : X→ℝ) (hF : Measurable F) (hI : Integrable F P)
    (hNonneg : ∀ x,0≤F x) (G : Set X) (hG : MeasurableSet G) (L U μ : ℝ)
    (_hL : 0≤L) (hLU : L<U) (hLow : ∀ x∈G,L≤F x) (hMean : (∫ x,F x ∂P)≤μ) :
    P.real {x | U≤F x}≤P.real Gᶜ+(μ-L*P.real G)/(U-L) := by
  let A := {x | U≤F x}
  let E := G∩A
  have hA : MeasurableSet A := measurableSet_le measurable_const hF
  have hE : MeasurableSet E := hG.inter hA
  let f := G.indicator (fun _=>L)
  let g := E.indicator (fun _=>U-L)
  have hDom (x : X) : f x+g x≤F x := by
    by_cases hx : x∈G
    · rw [show f x=L from indicator_of_mem hx _]
      by_cases he : x∈A
      · have hxE : x∈E := ⟨hx,he⟩
        have hh : g x=U-L := indicator_of_mem hxE _
        rw [hh]
        change U≤F x at he
        linarith only [he]
      · have hh : g x=0 := indicator_of_notMem (fun (h : x∈E)=>he h.2) _
        rw [hh,add_zero]
        exact hLow x hx
    · have h₁ : f x=0 := indicator_of_notMem hx _
      have h₂ : g x=0 := indicator_of_notMem (fun (h : x∈E)=>hx h.1) _
      rw [h₁,h₂,add_zero]
      exact hNonneg x
  have hf : Integrable f P := (integrable_const L).indicator hG
  have hg : Integrable g P := (integrable_const (U-L)).indicator hE
  have hB := (integral_mono (hf.add hg) hI hDom).trans hMean
  change (∫ x,f x+g x ∂P)≤μ at hB
  rw [integral_add hf hg] at hB
  change (∫ x,G.indicator (fun _=>L) x ∂P)+(∫ x,E.indicator (fun _=>U-L) x ∂P)≤μ at hB
  rw [integral_indicator_const _ hG,integral_indicator_const _ hE,smul_eq_mul,smul_eq_mul] at hB
  have hSmall : P.real E≤(μ-L*P.real G)/(U-L) :=
    (le_div_iff₀ (sub_pos.mpr hLU)).mpr (by linarith only [hB])
  have hIncl : A⊆Gᶜ∪E := by
    intro x hx
    by_cases hxG : x∈G
    · exact Or.inr ⟨hxG,hx⟩
    · exact Or.inl hxG
  exact (measureReal_mono hIncl).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl hSmall))

end MultiplicativeConvolutions.OneSidedMeanTail
