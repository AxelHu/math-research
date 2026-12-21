import CutOverlaps.RatioRecover

/-! A uniform price for the vector of symbol counts. -/

noncomputable section
open Set MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Similarity
open Cells

variable {A : Type*} [MeasurableSpace A] [Nonempty A] [MeasurableSingletonClass A]
    [Fintype A]

theorem price (p : Process A) (n : ℕ) :
    entropyOf p (counts A n) ≤ (Fintype.card A:ℝ)*(Real.log (n+1)/Real.log 2) := by
  have all : Lists (counts A n) (trivialCells A) (Fintype.card (A → Fin (n+1))) := by
    intro _
    let cell := fun a : A → Fin (n+1) => {y | tally n y = a}
    refine ⟨Finset.univ.image cell,
      Finset.card_image_le.trans_eq Finset.card_univ,?_⟩
    intro y _
    rw [counts_at]
    exact Finset.mem_image.mpr ⟨tally n y,Finset.mem_univ _,rfl⟩
  have size : Fintype.card (A → Fin (n+1)) = (n+1)^Fintype.card A := by
    rw [Fintype.card_fun,Fintype.card_fin]
  have pos : 0 < Fintype.card (A → Fin (n+1)) := by rw [size]; positivity
  refine (all.price p.law pos MeasurableSet.univ).trans_eq ?_
  rw [MeasureTheory.probReal_univ,one_mul,bits,size]
  push_cast
  rw [one_div,Real.log_inv,neg_neg,Real.log_pow,mul_div_assoc]

end CutOverlaps.Dictionary.Similarity
