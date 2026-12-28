module
public import CommutingLifts.CollisionsSection
public import CommutingLifts.CollisionsSeparate

/-!
# Locality of the scalar threshold when all retained edges lie in one subset
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions Cumulants.ColorTable Cumulants.Blocks
open MvPolynomial Matrix Equiv Finset
open scoped Classical

namespace Split

variable {K T V C L : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C]
    [LinearOrder L] [Fintype T] [Fintype V] [Fintype C] [Fintype L]
    [Field K]
    (g : Grid V C T) {s : ℕ} (p : T → Prop)

attribute [local instance high] regionEq


open Bridge Filtered
variable {g} (D : g.Setting s) (π : Part s) {u : T → K}

/-- All nontrivial classes on represented labels lie in the chosen union. -/
def Supported := ∀ e : Edge T, joins D.c π e → p e.val.1 ∧ p e.val.2

omit [Fintype T] in
theorem preserved (hs : Supported p D π) : Preserves p (Setoid.comap D.c π) := by
  intro a b h
  rcases lt_trichotomy a b with h'|rfl|h'
  · have he := hs ⟨(a,b),h'⟩ h
    exact iff_of_true he.1 he.2
  · exact Iff.rfl
  · have he := hs ⟨(b,a),h'⟩ (π.symm h)
    exact iff_of_true he.2 he.1

omit [Fintype T] in
theorem support_bot (hc : Function.Injective D.c) : Supported p D ⊥ :=
  fun e h => (e.property.ne (hc h)).elim

def pair {A : Type*} [LinearOrder A] (e : Edge A) (a : A) :=
  a = e.val.1 ∨ a = e.val.2

omit [Fintype T] in
theorem support_pair (hc : Function.Injective D.c) (e : Edge T) :
    Supported (pair e) D (onePair D.c e) := by
  intro f h
  have he := (unique_pair hc e f).mp h
  rw [he]
  exact ⟨Or.inl rfl,Or.inr rfl⟩

omit [Fintype L] in
theorem no_cost (hs : Supported p D π) (i : Index (part g (Outside p)) L) :
    weight (restrict (Outside p) D) π i = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  exact ite_eq_right (fun h => e.val.1.property (hs (forget e) h).1)

omit [Fintype L] in
theorem weight_cut (hs : Supported p D π) (i : Index g L) :
    weight D π i = weight (restrict p D) π (sideIndex g p i) := by
  rw [weight_split p D π (preserved p D π hs),no_cost p D π hs,add_zero]

theorem outside_levels (hc : Function.Injective D.c) (hs : Supported p D π)
    (hu : RegularAt D u π) (n : ℕ) :
    atMost (restrict (Outside p) D) π (u ∘ Subtype.val) L n =
      atMost (restrict (Outside p) D) ⊥ (u ∘ Subtype.val) L 0 :=
  levels_full _ (Stock.all _ L) (inj (Outside p) D hc) (regular_restrict (Outside p) D π hu)
    (fun i => (no_cost p D π hs i).trans_le (Nat.zero_le _))

end Split

end Collisions

end
end CommutingLifts
