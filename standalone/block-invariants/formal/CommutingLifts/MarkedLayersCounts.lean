module
public import CommutingLifts.MarkedLayersCollision

/-!
# Equality on both sides of every simultaneous fixed-point count
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MarkedLayers

open Finset
open scoped Classical

namespace Small

theorem same_order (b : Bool) : Nat.card (E b) = 147 := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_prod]
  simp [Y, C, ZMod.card]

/- The set acted upon may consist of partial graphs. All that is
needed is a commuting left action of the two full automorphism groups. -/
variable (X : Type*) [MulAction (Ω × Ω) X]

def Joint (a b : Bool) (i : Pairs a) (j : Pairs b) (z : X) : Prop :=
  (embed a i.val.1, embed b j.val.1) • z = z ∧
  (embed a i.val.2, embed b j.val.2) • z = z

abbrev Counted (a b : Bool) := Σ t : Pairs a × Pairs b,
    {x : X // Joint X a b t.1 t.2 x}

theorem all_paired (a b : Bool) :
    ∃ e : Pairs a ≃ Pairs b, ∀ i, ∃ g : Ω,
      g * embed a i.val.1 * g⁻¹ = embed b (e i).val.1 ∧
      g * embed a i.val.2 * g⁻¹ = embed b (e i).val.2 := by
  by_cases h : a = b
  · subst b
    exact ⟨Equiv.refl _, fun i => ⟨1, by simp⟩⟩
  cases a <;> cases b
  · exact (h rfl).elim
  · exact paired
  · obtain ⟨e,he⟩ := paired
    refine ⟨e.symm, ?_⟩
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    obtain ⟨g,h₁,h₂⟩ := he j
    exact ⟨g⁻¹, by simp [← h₁, mul_assoc], by simp [← h₂, mul_assoc]⟩
  exact (h rfl).elim

theorem move_fixed (s t g : Ω × Ω) (z : X) (h : g*s*g⁻¹ = t) :
    s • z = z ↔ t • (g • z) = g • z := by
  rw [← h, mul_smul, inv_smul_smul, mul_smul]
  exact (MulAction.injective g).eq_iff.symm

theorem uniform (a b c d : Bool) :
    Nat.card (Counted X a b) = Nat.card (Counted X c d) := by
  obtain ⟨e,he⟩ := all_paired a c
  obtain ⟨f,hf⟩ := all_paired b d
  choose g hg using he
  choose h hh using hf
  apply Nat.card_congr
  apply Equiv.sigmaCongr (e.prodCongr f)
  rintro ⟨i,j⟩
  apply Equiv.subtypeEquiv (MulAction.toPerm (g i,h j))
  intro z
  exact and_congr (move_fixed X _ _ (g i,h j) z (Prod.ext (hg i).1 (hh j).1))
    (move_fixed X _ _ (g i,h j) z (Prod.ext (hg i).2 (hh j).2))

end Small

end MarkedLayers

end
end CommutingLifts
