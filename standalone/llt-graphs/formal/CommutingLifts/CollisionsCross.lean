module
public import CommutingLifts.CollisionsPairSplit

/-!
# Independent permutations on the two sides of a union of blocks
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
    [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    (g : Grid V C T) {s : ℕ} (p : T → Prop)


section
variable {U R : Type*} (a : U → Prop)

def combine (x : Subtype a → R) (y : Subtype (Outside a) → R) (i : U) : R :=
  if h : a i then x ⟨i,h⟩ else y ⟨i,h⟩

@[simp] theorem combine_in (x : Subtype a → R) (y : Subtype (Outside a) → R) (i : Subtype a) :
    combine a x y i.val = x i := dite_eq_left i.property

@[simp] theorem combine_out (x : Subtype a → R) (y : Subtype (Outside a) → R)
    (i : Subtype (Outside a)) :
    combine a x y i.val = y i := dite_eq_right i.property

def halves : Subtype a ⊕ Subtype (Outside a) ≃ U := sumCompl a

theorem halves_l (i : Subtype a) : halves a (Sum.inl i) = i.val := rfl
theorem halves_r (i : Subtype (Outside a)) : halves a (Sum.inr i) = i.val := rfl

def both (u : Perm (Subtype a)) (v : Perm (Subtype (Outside a))) : Perm U :=
  (halves a).permCongr (u.sumCongr v)

theorem both_in (u : Perm (Subtype a)) (v : Perm (Subtype (Outside a))) (i : Subtype a) :
    both a u v i.val = (u i).val := by
  rw [both,permCongr_apply,← halves_l a i,symm_apply_apply]
  rfl

theorem both_out (u : Perm (Subtype a)) (v : Perm (Subtype (Outside a)))
    (i : Subtype (Outside a)) :
    both a u v i.val = (v i).val := by
  rw [both,permCongr_apply,← halves_r a i,symm_apply_apply]
  rfl

theorem sign [DecidableEq U] [Fintype U]
    (u : Perm (Subtype a)) (v : Perm (Subtype (Outside a))) :
    Perm.sign (both a u v) = Perm.sign u * Perm.sign v := by
  unfold both
  rw [Perm.sign_permCongr]
  exact Perm.sign_sumCongr u v

theorem both_inj : Function.Injective
    (fun w : Perm (Subtype a) × Perm (Subtype (Outside a)) => both a w.1 w.2) := by
  intro x y h
  apply Prod.ext
  · ext i
    exact (both_in a x.1 x.2 i).symm.trans ((Perm.ext_iff.mp h _).trans (both_in a y.1 y.2 i))
  · ext i
    exact (both_out a x.1 x.2 i).symm.trans ((Perm.ext_iff.mp h _).trans (both_out a y.1 y.2 i))

end

abbrev side (x : V) := p (g.tag x)

omit [Fintype T] [Fintype C] in
theorem perms (u : Perm (g.Region p)) (v : Perm (g.Region (Outside p))) :
    both (side g p) u v ∈ g.group ↔
      u ∈ (part g p).group ∧ v ∈ (part g (Outside p)).group := by
  rw [g.member,Grid.member,Grid.member]
  constructor
  · intro h
    exact ⟨fun i => Subtype.ext ((congrArg g.col (both_in (side g p) u v i)).symm.trans
        (h i.val)),
      fun i => Subtype.ext ((congrArg g.col (both_out (side g p) u v i)).symm.trans
        (h i.val))⟩
  · rintro ⟨hu,hv⟩ i
    by_cases hi : side g p i
    · exact (congrArg g.col (both_in (side g p) u v ⟨i,hi⟩)).trans
        (congrArg Subtype.val (hu ⟨i,hi⟩))
    · exact (congrArg g.col (both_out (side g p) u v ⟨i,hi⟩)).trans
        (congrArg Subtype.val (hv ⟨i,hi⟩))

end Split

end Collisions

end
end CommutingLifts
