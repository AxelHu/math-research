module
public import CommutingLifts.CumulantsBundle

/-!
# Ordered pairs in color blocks and restriction of inversion counts
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Blocks
open ColorTable Restrictions Finset Equiv
open scoped Classical
variable {T J V : Type*} [LinearOrder T]

abbrev Slice (b : T → J) (j : J) := {t // b t = j}

def forget {p : T → Prop} (z : Pairs (Subtype p)) : Pairs T :=
  ⟨(z.val.1.val,z.val.2.val),z.property⟩

def split (b : T → J) :
    ((j : J) × Pairs (Slice b j)) ≃ {z : Pairs T // b z.val.1 = b z.val.2} where
  toFun z := ⟨forget z.2,z.2.val.1.property.trans z.2.val.2.property.symm⟩
  invFun z := ⟨b z.val.val.1, (⟨z.val.val.1,rfl⟩,⟨z.val.val.2,z.property.symm⟩),
    z.val.property⟩
  left_inv := by
    rintro ⟨j,⟨⟨⟨t,ht⟩,u⟩,he⟩⟩
    change b t = j at ht
    subst j
    rfl
  right_inv _ := rfl

variable [Fintype T] [Fintype J] {s : ℕ}

theorem internal (b : T → J) (f : Pairs T → ℕ) :
    (∑ j, ∑ z : Pairs (Slice b j), f (forget z)) =
    ∑ z : Pairs T, if b z.val.1 = b z.val.2 then f z else 0 := by
  rw [← sum_filter]
  have he := Equiv.sum_comp (split b) (fun z => f z.val)
  rw [Fintype.sum_sigma] at he
  refine he.trans ?_
  symm
  exact sum_subtype _ (fun z => by simp) f

def block (c : T → Clr s) (π : Part s) (t : T) : Quotient π := Quotient.mk π (c t)

theorem partition (c : T → Clr s) (π : Part s) (f : Pairs T → ℕ) :
    (∑ j, ∑ z : Pairs (Slice (block c π) j), f (forget z)) =
    ∑ z : Pairs T, if π (c z.val.1) (c z.val.2) then f z else 0 := by
  have e := internal (block c π) f
  refine Eq.trans ?_ (e.trans ?_)
  · refine sum_congr (Alternant.univ_eq _ _) fun j _ => ?_
    exact sum_congr (Alternant.univ_eq _ _) (fun _ _ => rfl)
  apply sum_congr rfl
  intro z _
  split
  · rename_i h
    exact (ite_eq_left (Quotient.exact h)).symm
  · rename_i h
    exact (ite_eq_right (fun e => h (Quotient.sound e))).symm

/-- Transfer a statistic counted by pairs of boxes to a subtuple. -/
theorem restrict_count {A B : Type*}
    (ι : A → B) (hi : Function.Injective ι) (p : A → A → Prop) (q : B → B → Prop)
    (hp : ∀ x y, p x y ↔ q (ι x) (ι y))
    (hq : ∀ x y, q x y → x ∈ Set.range ι ∧ y ∈ Set.range ι) :
    Nonempty ({z : A × A // p z.1 z.2} ≃ {z : B × B // q z.1 z.2}) := by
  let f := fun z : {z : A × A // p z.1 z.2} =>
    (⟨(ι z.val.1,ι z.val.2),(hp _ _).mp z.property⟩ : {z : B × B // q z.1 z.2})
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro x y he
    exact Subtype.ext (Prod.ext (hi (congrArg (fun z => z.val.1) he))
      (hi (congrArg (fun z => z.val.2) he)))
  · rintro ⟨⟨x,y⟩,he⟩
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := hq x y he
    exact ⟨⟨(a,b),(hp a b).mpr he⟩,rfl⟩

end Blocks

end Cumulants

end
end CommutingLifts
