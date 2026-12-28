module
public import CommutingLifts.CollisionsSubgrid

/-!
# Products and sums on internal pairs, with unchanged column multiplicities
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


def Outside {α : Type*} (p : α → Prop) (x : α) := ¬ p x

section
variable {A : Type*} [CommMonoid A]

omit [Fintype T] in
theorem forget_inj : Function.Injective (forget (p := p)) := by
  intro e f h
  exact Subtype.ext (Prod.ext
    (Subtype.ext (congrArg (fun t : Pairs T => t.val.1) h))
    (Subtype.ext (congrArg (fun t : Pairs T => t.val.2) h)))

@[to_additive]
theorem prod_inside (f : Pairs T → A) :
    (∏ z : Pairs (Subtype p), f (forget z)) =
      ∏ e : Pairs T, if p e.val.1 ∧ p e.val.2 then f e else 1 := by
  rw [← prod_filter]
  apply prod_bij (fun z _ => forget z)
  · intro z _
    exact mem_filter.mpr ⟨mem_univ _,z.val.1.property,z.val.2.property⟩
  · intro a _ b _ h
    exact forget_inj p h
  · intro e h
    obtain ⟨_,ha,hb⟩ := mem_filter.mp h
    exact ⟨⟨(⟨e.val.1,ha⟩,⟨e.val.2,hb⟩),e.property⟩,mem_univ _,rfl⟩
  · intro _ _
    rfl

@[to_additive]
theorem prod_split (f : Pairs T → A) (h : ∀ e, (p e.val.1 ↔ p e.val.2) ∨ f e = 1) :
    (∏ e, f e) = (∏ z : Pairs (Subtype p), f (forget z)) *
      ∏ z : Pairs (Subtype (Outside p)), f (forget z) := by
  rw [prod_inside p,prod_inside (Outside p),← prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  rcases h e with h|h
  · by_cases ha : p e.val.1
    · simp [Outside,ha,h.mp ha]
    · simp [Outside,ha,mt h.mpr ha]
  · simp [h]

end

omit [Fintype T] [Fintype C] [Fintype V] in
theorem step (z : Pairs (Columns g p)) (u v : g.Region p) :
    (part g p).Step z u v ↔ g.Step (forget z) u.val v.val := by
  simp only [Grid.Step,Grid.On,Grid.Attack,Grid.ct,part,forget,Subtype.ext_iff]
  rfl

omit [Fintype T] [Fintype C] in
theorem base (z : Pairs (Columns g p)) : (part g p).base z = g.base (forget z) := by
  have h (u : V) (hu : g.On (forget z) u) :
      u ∈ Set.range (fun v : g.Region p => v.val) := by
    suffices hp : p (g.diag (g.col u)) from ⟨⟨u,hp⟩,rfl⟩
    rcases hu with hu|hu
    · rw [hu]; exact z.val.1.property
    · rw [hu]; exact z.val.2.property
  apply Fintype.card_congr
  apply Classical.choice
  exact restrict_count (fun v : g.Region p => v.val) Subtype.val_injective
    (fun u v => (part g p).Step z u v ∧ (part g p).level v < (part g p).level u)
    (fun u v => g.Step (forget z) u v ∧ g.level v < g.level u)
    (fun u v => and_congr (step g p z u v) Iff.rfl)
    (fun u v he => ⟨h u he.1.2.1,h v he.1.2.2⟩)

end Split

end Collisions

end
end CommutingLifts
