import CutOverlaps.BookDraws

/-! A finite dictionary supplies a uniform entropy bound
as soon as each possible output has a representation. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.Dictionary
open Cells

variable {E I X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    [Fintype I] {f : X → E}

theorem encoded (g : I → E) (cover : ∀ x, ∃ i, f x = g i) :
    Lists (label f) (blank X) (Fintype.card I) := by
  intro _
  let code := fun i => {x | f x = g i}
  refine ⟨Finset.univ.image code,Finset.card_image_le.trans_eq Finset.card_univ,?_⟩
  intro y _
  obtain ⟨i,eq⟩ := cover y
  refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
  change {x | f x = g i} = {x | f x = f y}
  rw [eq]

theorem choices {m : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (g : (I → Fin (m+1)) → E) (cover : ∀ x, ∃ i, f x = g i) :
    price μ f ≤ (Fintype.card I:ℝ) * (Real.log (m+1)/Real.log 2) := by
  have size : Fintype.card (I → Fin (m+1)) = (m+1)^(Fintype.card I) := by
    rw [Fintype.card_fun,Fintype.card_fin]
  have pos : 0 < Fintype.card (I → Fin (m+1)) := by rw [size]; positivity
  refine ((encoded g cover).price μ pos MeasurableSet.univ).trans_eq ?_
  rw [probReal_univ,one_mul,bits,size]
  push_cast
  rw [one_div,Real.log_inv,neg_neg,Real.log_pow,mul_div_assoc]

end CutOverlaps.Dictionary
