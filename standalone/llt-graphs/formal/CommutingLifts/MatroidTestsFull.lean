module
public import CommutingLifts.MatroidTestsJoin

/-!
# Completing a strip tuple by precisely its missing components
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions

namespace Rooks

variable {s : ℕ} {V : Type*} (R : Rooks s V) (o : OrderCode s)

abbrev Missing := {a : Clr s // a ∉ Set.range R.tag}

def outside : Rooks s R.Missing := fillers o (Function.Embedding.subtype _)

theorem sparse_outside : Function.Injective (R.outside o).level := by
  intro i j he
  exact Subtype.ext (o.injective (Fin.ext he))

variable [Fintype V]

theorem full : Function.Surjective ((R.outside o).join R).tag := by
  intro a
  by_cases h : a ∈ Set.range R.tag
  · obtain ⟨i,rfl⟩ := h
    exact ⟨Sum.inr i, rfl⟩
  · exact ⟨Sum.inl ⟨a,h⟩, rfl⟩

theorem full_card (h : Function.Injective R.tag) :
    Fintype.card (R.Missing ⊕ V) = s+1 := by
  have hc : Fintype.card (Set.range R.tag) = Fintype.card V :=
    (Fintype.card_congr (Equiv.ofInjective R.tag h)).symm
  have hle := Fintype.card_le_of_injective _ h
  rw [Fintype.card_sum, Fintype.card_subtype_compl (fun a => a ∈ Set.range R.tag), hc, Nat.sub_add_cancel hle]
  simp [Clr]

theorem complete_test (f : Bag s → ℤ) (x y : ℤ) :
    ((R.outside o).join R).test o f x y =
      (x+y)^Fintype.card R.Missing * R.test o f x y := by
  rw [join_test, sparse _ _ (R.sparse_outside o)]
  simp

end Rooks

end MatroidTests

end
end CommutingLifts
