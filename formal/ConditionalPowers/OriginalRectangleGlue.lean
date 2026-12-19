import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Filter
namespace ConditionalPowers.OriginalRectangleGlue
variable {A X V : Type*} [MeasurableSpace A] [MeasurableSpace X]
/-- Countable localized parameter tests, in contrast with a pointwise choice of
a good exceptional set for each source address. The same filter statement
then supplies all the reciprocal gains to the transfer lemma. Source
rectangles and parameter patches can repeat or overlap. -/
theorem cover {ι : Type*} [Countable ι]
    (ν : Measure A) (μ : Measure X) [SFinite μ] (Ω : Set X)
    (S : ι → Set A) (hS : ∀ j,MeasurableSet (S j))
    (v : ι → V) (cyl : V → Set X)
    (sub : ∀ j,cyl (v j) ⊆ Ω)
    (full : ∀ᵐ p ∂ν.prod (μ.restrict Ω),∃ j,p.1∈S j ∧ p.2∈cyl (v j))
    (Test : ℕ → A → V → Prop)
    (test : ∀ n,0<n → ∀ j,∀ᵐ a ∂ν.restrict (S j),Test n a (v j)) :
    ∀ᵐ a ∂ν, ∀ n,0<n → ∃ P : Set V,
      (∀ w∈P,cyl w⊆Ω) ∧ (∀ᵐ x ∂μ.restrict Ω,x∈⋃ w∈P,cyl w) ∧
      ∀ w∈P,Test n a w := by
  classical
  have good : ∀ᵐ a ∂ν,∀ n,0<n → ∀ j,a∈S j → Test n a (v j) := by
    refine ae_all_iff.mpr fun n=>?_
    by_cases hn:0<n
    · exact (ae_all_iff.mpr fun j=>(ae_restrict_iff' (hS j)).mp (test n hn j)).mono fun a h _=>h
    · exact ae_of_all _ (fun _ hp=>(hn hp).elim)
  have split : ∀ᵐ a ∂ν,∀ᵐ x ∂μ.restrict Ω, ∃ j,a∈S j ∧ x∈cyl (v j) :=
    Measure.ae_ae_of_ae_prod full
  filter_upwards [good,split] with a ha hcover
  intro n hn
  let P : Set V := v '' {j | a∈S j}
  refine ⟨P,?_,?_,?_⟩
  · rintro _ ⟨j,_,rfl⟩; exact sub j
  · filter_upwards [hcover] with x hx
    obtain ⟨j,hj,hx⟩:=hx
    exact mem_iUnion₂.mpr ⟨v j,⟨j,hj,rfl⟩,hx⟩
  · rintro _ ⟨j,hj,rfl⟩; exact ha n hn j hj
#print axioms cover
end ConditionalPowers.OriginalRectangleGlue
