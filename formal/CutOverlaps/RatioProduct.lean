import CutOverlaps.FactorRate

/-! Scalar factors commute through the linear letters,
so the scalars in a product are recovered from the
letter counts. The other factors need not commute. -/

noncomputable section
open Finset MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Similarity

variable {A E : Type*} [AddCommMonoid E] [Module ℝ E]
    (r : A → ℝ) (U : A → Module.End ℝ E)

def parts (a : A) : AddMonoid.End E := (r a • U a).toAddMonoidHom

theorem action (n : ℕ) (x : Path A) (y : E) :
    multiply (parts r U) n x y = (∏ i ∈ range n, r (x i)) • multiply U n x y := by
  induction n generalizing y with
  | zero => rw [range_zero,prod_empty,one_smul]; rfl
  | succ n ih =>
    change multiply (parts r U) n x (r (x n) • U (x n) y) =
      (∏ i ∈ range (n+1), r (x i)) • multiply U n x (U (x n) y)
    rw [ih,map_smul,prod_range_succ,mul_smul]

def tally (n : ℕ) (x : Path A) (a : A) : Fin (n+1) :=
  ⟨((range n).filter fun k : ℕ => x k = a).card,
    Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (card_range n))⟩

theorem tally_depends (n : ℕ) : Depends n (tally (A := A) n) := by
  intro x y h
  funext a
  apply Fin.ext
  change ((range n).filter fun k : ℕ => x k = a).card =
    ((range n).filter fun k : ℕ => y k = a).card
  apply congrArg card
  apply filter_congr
  intro i hi
  have eq : x i = y i := by simpa only [block,Nat.cast_zero,zero_add] using congrFun h ⟨i,mem_range.mp hi⟩
  rw [eq]

theorem scalars [Fintype A] (n : ℕ) (x : Path A) :
    (∏ i ∈ range n, r (x i)) = ∏ a, r a ^ (tally n x a).val := by
  have maps (i : ℕ) (_ : i ∈ range n) : x i ∈ univ := mem_univ _
  rw [←prod_fiberwise_of_maps_to maps]
  refine prod_congr rfl ?_
  intro a _
  refine Eq.trans (b := ∏ _ ∈ (range n).filter (fun i : ℕ => x i = a), r a) ?_ ?_
  · exact prod_congr rfl fun i hi => congrArg r (mem_filter.mp hi).2
  rw [prod_const]
  rfl

end CutOverlaps.Dictionary.Similarity
