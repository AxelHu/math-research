module

public import OrderedPhases.Counts
public import Mathlib.GroupTheory.Abelianization.Defs

@[expose] public section

/-!
# Splicing corrections without changing row counts

For an arbitrary group-valued row map the alternating words of zero
net count evaluate exactly to the derived subgroup of the alternating
image. This identifies the precise obstruction to ordered lifting.
-/

namespace OrderedPhases

variable {X G : Type*} [Group G] (u : X → G)

def image : Subgroup G where
  carrier := {g | ∃ w : Word X, readWord u w = g}
  one_mem' := ⟨[],rfl⟩
  mul_mem' := by
    rintro _ _ ⟨v,rfl⟩ ⟨w,rfl⟩
    exact ⟨v ++ w,readWord_append _ _ _⟩
  inv_mem' := by
    rintro _ ⟨w,rfl⟩
    exact ⟨opposite w,readWord_opposite _ _⟩

theorem readWord_mem (w : Word X) : readWord u w ∈ image u := ⟨w,rfl⟩

theorem pair_mem (x y : X) : u x * (u y)⁻¹ ∈ image u :=
  ⟨[(x,y)],by simp [readWord]⟩

theorem normalize (c : G) (w : Word X) :
    readWord (fun x => u x * c⁻¹) w = readWord u w := by
  simp [readWord,mul_assoc]

theorem readWord_abelian {A : Type*} [CommGroup A] (f : X → A) (w : Word X) :
    Additive.ofMul (readWord f w) = signed (fun x => Additive.ofMul (f x)) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change Additive.ofMul (f a.1 * (f a.2)⁻¹ * readWord f w) =
      (Additive.ofMul (f a.1) - Additive.ofMul (f a.2)) +
        signed (fun x => Additive.ofMul (f x)) w
    rw [← ih,sub_eq_add_neg]
    rfl

variable [DecidableEq X]

def corrections : Subgroup G where
  carrier := {g | ∃ w : Word X, readWord u w = g ∧ count w = 0}
  one_mem' := ⟨[],rfl,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨v,rfl,hv⟩ ⟨w,rfl,hw⟩
    exact ⟨v ++ w,readWord_append _ _ _,by rw [count_append,hv,hw,zero_add]⟩
  inv_mem' := by
    rintro _ ⟨w,rfl,hw⟩
    exact ⟨opposite w,readWord_opposite _ _,by rw [count_opposite,hw,neg_zero]⟩

theorem derived_le_corrections : ⁅image u,image u⁆ ≤ corrections u := by
  apply Subgroup.commutator_le.mpr
  rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩
  refine ⟨v ++ w ++ opposite v ++ opposite w,?_,?_⟩
  · simp only [readWord_append,readWord_opposite,commutatorElement_def]
  simp only [count_append,count_opposite]
  abel

theorem splice {w : Word X} (h : readWord u w ∈ ⁅image u,image u⁆) :
    ∃ v : Word X, readWord u v = 1 ∧ count v = count w := by
  obtain ⟨c,hc,hz⟩ := derived_le_corrections u h
  refine ⟨w ++ opposite c,?_,?_⟩
  · rw [readWord_append,readWord_opposite,hc,mul_inv_cancel]
  rw [count_append,count_opposite,hz,neg_zero,add_zero]

variable [Fintype X]

theorem zero_count_abelian {A : Type*} [CommGroup A] (f : X → A) {w : Word X}
    (hw : count w = 0) : readWord f w = 1 := by
  apply Additive.ofMul.injective
  rw [readWord_abelian,← eval_count,hw,map_zero]
  rfl

theorem corrections_eq_derived [Nonempty X] : corrections u = ⁅image u,image u⁆ := by
  refine le_antisymm ?_ (derived_le_corrections u)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rintro _ ⟨w,rfl,hw⟩
  let v (x : X) : image u := ⟨_,pair_mem u x x₀⟩
  rw [← Subgroup.map_subtype_commutator]
  refine ⟨readWord v w,?_,?_⟩
  · rw [← Group.Abelianization.ker_of]
    change Group.Abelianization.of (readWord v w) = 1
    rw [map_readWord]
    exact zero_count_abelian _ hw
  rw [map_readWord]
  exact normalize u (u x₀) w

end OrderedPhases
