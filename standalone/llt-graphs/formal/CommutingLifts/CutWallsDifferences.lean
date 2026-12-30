module
public import CommutingLifts.CutWallsAdapted
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Tactic.Ring

/-!
# Mixed differences at an arbitrary base and the independent-set expansion
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CutWalls

open Finset
open scoped Classical

namespace Differences
variable {ι : Type*} [DecidableEq ι]

/-- F S T is a coefficient after splitting at S and raising the gaps in T.
Outside the independent supports set F to zero. -/
def Step (F : Finset ι → Finset ι → ℕ) : Prop :=
  ∀ S T i, Disjoint S T → i ∉ S → i ∉ T →
      F S (insert i T) = F S T + F (insert i S) T

variable {F : Finset ι → Finset ι → ℕ} (step : Step F)

include step in
theorem expand (S T : Finset ι) (h : Disjoint S T) :
    F S T = ∑ A ∈ T.powerset, F (S ∪ A) ∅ := by
  induction T using Finset.induction_on generalizing S with
  | empty => simp
  | @insert i T hi ih =>
    obtain ⟨his, hd⟩ := disjoint_insert_right.mp h
    rw [step S T i hd his hi, ih S hd, ih (insert i S) (disjoint_insert_left.mpr ⟨hi, hd⟩),
      sum_powerset_insert hi]
    simp only [insert_union, union_insert]

def mixed (F : Finset ι → Finset ι → ℕ) (S T I : Finset ι) : ℤ :=
  ∑ A ∈ I.powerset, (-1 : ℤ) ^ (I.card - A.card) * F S (T ∪ A)

include step in
theorem increase (S T I : Finset ι) (h : Disjoint S T)
    (hs : Disjoint S I) (ht : Disjoint T I) :
    mixed F S T I = F (S ∪ I) T := by
  induction I using Finset.induction_on generalizing S with
  | empty => simp [mixed]
  | @insert i I hi ih =>
    obtain ⟨his, hs⟩ := disjoint_insert_right.mp hs
    obtain ⟨hit, ht⟩ := disjoint_insert_right.mp ht
    rw [union_insert, ← insert_union]
    rw [← ih (insert i S) (disjoint_insert_left.mpr ⟨hit, h⟩)
      (disjoint_insert_left.mpr ⟨hi, hs⟩) ht]
    unfold mixed
    rw [sum_powerset_insert hi, ← sum_add_distrib]
    apply sum_congr rfl
    intro A hA
    have ha := mem_powerset.mp hA
    have hn : i ∉ A := fun he => hi (ha he)
    have hc := card_le_card ha
    have hda := Disjoint.mono_right ha hs
    rw [union_insert, step S (T ∪ A) i (disjoint_union_right.mpr ⟨h, hda⟩)
       his (notMem_union.mpr ⟨hit, hn⟩), card_insert_of_notMem hi, card_insert_of_notMem hn,
       Nat.add_sub_add_right, show I.card + 1 - A.card = I.card - A.card + 1 by omega,
       pow_succ, Nat.cast_add]
    ring

include step in
theorem positive (S T I : Finset ι) (h : Disjoint S T)
    (hs : Disjoint S I) (ht : Disjoint T I) :
    0 ≤ mixed F S T I := by
  rw [increase step S T I h hs ht]
  exact Int.natCast_nonneg _

include step in
theorem conflict (S T I : Finset ι) (h : Disjoint S T)
    (hs : Disjoint S I) (ht : Disjoint T I) (a b : ι)
    (ha : a ∈ I) (hb : b ∈ I)
    (ban : ∀ R U, a ∈ R → b ∈ R → F R U = 0) :
    mixed F S T I = 0 := by
  rw [increase step S T I h hs ht, ban _ _ (mem_union_right _ ha) (mem_union_right _ hb)]
  simp

include step in
/-- In one fixed grade each right-hand side of the split is a subspace of
lifted representatives. The one-step recurrence suffices to span at all T. -/
theorem common {K X W : Type*} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] [AddCommGroup W] [Module K W]
    {L : Finset ι → Submodule K X} (e : Adapted.Detection L W)
    (spaces : Finset ι → Submodule K X)
    (incl : ∀ T S, S ⊆ T → L S ≤ spaces T)
    (original : ∀ T, Module.finrank K (spaces T) = F ∅ T)
    (split : ∀ S, Module.finrank K (L S) = F S ∅) (T : Finset ι) :
    (Adapted.assemble L T).range = spaces T := by
  apply Adapted.common e T _ (incl T)
  rw [original, expand step ∅ T (by simp)]
  simp only [empty_union, split]

end Differences

end CutWalls

end
end CommutingLifts
