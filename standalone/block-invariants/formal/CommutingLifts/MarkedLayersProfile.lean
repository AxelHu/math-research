module
public import CommutingLifts.MarkedLayersTwist

/-!
# Fixed dimensions, preservation of area, and the example in characteristic two
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MarkedLayers

open Finset
open scoped Classical

namespace Twist

open Module

variable {A : Type*} [CommRing A]

theorem both_neg (x y : A × A) : area (-x) (-y) = area x y := by simp [area]

theorem signs {x y z w : A × A}
    (hx : z = x ∨ z = -x) (hy : w = y ∨ w = -y)
    (hs : z+w = x+y ∨ z+w = -(x+y)) : area z w = area x y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · rcases hs with h | h
    · rw [add_left_cancel h]
    · rw [neg_add] at h
      exact (congrArg (fun t => area t (-y)) (add_right_cancel h)).trans (both_neg _ _)
  · rcases hs with h | h
    · rw [add_right_cancel h]
    · rw [neg_add] at h
      exact (congrArg (fun t => area (-x) t) (add_left_cancel h)).trans (both_neg _ _)
  · exact both_neg _ _

abbrev Plane := ZMod 3 × ZMod 3

def fixed (v : Plane) : ℕ :=
  (if v.1 = 0 then 1 else 0) + (if v.2 = 0 then 2 else 0) +
    (if v.1+v.2 = 0 then 3 else 0)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
theorem determines : ∀ a b : Plane, fixed a = fixed b → a = b ∨ a = -b := by
  decide +kernel

/-- Works even for a partial match, with no need to enumerate subgroups. -/
theorem local_area {J : Type*} [AddCommGroup J] (f g : J →+ Plane)
    (h : ∀ z, fixed (f z) = fixed (g z)) (x y : J) :
    area (f x) (f y) = area (g x) (g y) := by
  apply signs (determines _ _ (h x)) (determines _ _ (h y))
  rw [← map_add, ← map_add]
  exact determines _ _ (h _)

variable {K : Type*} [Field K] (ζ : ZMod 3 → K) (hinj : Function.Injective ζ)
include hinj

theorem example_gap {I : Type*} [Fintype I] {Q : I → Type*}
    [∀ i, Fintype (Q i)] [∀ i, AddCommGroup (Q i)] (f g : ∀ i, Q i →+ Plane)
    (fixed_eq : ∀ i x, fixed (f i x) = fixed (g i x))
    (i : I) (surj : Function.Surjective (g i)) :
    total ζ (fun j => ⇑(f j)) (fun j => ⇑(g j)) 1 2 <
    total ζ (fun j => ⇑(f j)) (fun j => ⇑(g j)) 1 1 := by
  obtain ⟨a,ha⟩ := surj (1,0)
  obtain ⟨b,hb⟩ := surj (0,1)
  refine gap ζ (fun j => ⇑(f j)) (fun j => ⇑(g j)) hinj (fun j => local_area _ _ (fixed_eq j)) (i₀ := i) (a := a) (b := b) ?_ ?_
  · simp [ha, hb, area]
  · decide

theorem split_nine (f : Plane →+ Plane) (h : ∀ v, fixed (f v) = fixed v) :
    finrank K (supported (pulled ζ f id 1 1)) = 9 := by
  have hd : Fintype.card Plane = 9 := by rw [Fintype.card_prod, ZMod.card]
  rw [← hd]
  apply full
  intro x y
  rw [compare _ hinj, one_mul, one_mul]
  exact local_area _ (AddMonoidHom.id Plane) h x y

theorem mixed_one (f : Plane →+ Plane) (h : ∀ v, fixed (f v) = fixed v) :
    finrank K (supported (pulled ζ f id 1 2)) = 1 := by
  rw [dimension, Fintype.card_subtype]
  have hreg (x : Plane) : regular (pulled ζ f id 1 2) x ↔ x = 0 := by
    have ha (y : Plane) : area (f x) (f y) = area x y :=
      local_area _ (AddMonoidHom.id Plane) h x y
    simp only [regular, compare _ hinj, ha, id_eq, one_mul, two_mul]
    constructor
    · intro hx
      have hz (y) : area x y = 0 := by
        apply add_left_cancel (a := area x y)
        rw [add_zero, ← hx]
      apply Prod.ext
      · simpa [area] using hz (0,1)
      · simpa [area] using hz (1,0)
    · rintro rfl y
      simp [area]
  have hs : univ.filter (regular (pulled ζ f id 1 2)) = {0} := by
    ext
    simp [hreg]
  rw [hs, card_singleton]

end Twist

end MarkedLayers

end
end CommutingLifts
