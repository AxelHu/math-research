module
public import CommutingLifts.CollisionsRectSimple
public import CommutingLifts.CollisionsCumulant

/-!
# Reconstruction and ordinary and cumulant comparisons for translated rectangles
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

universe u
namespace Motion
open Split Regular

variable {V W T : Type u} {C H K L : Type*} [Field K] [LinearOrder V] [LinearOrder W]
    [Fintype V] [Fintype W] [LinearOrder L] [Fintype L]
    [LinearOrder T] [Fintype T] [LinearOrder C] [Fintype C] [LinearOrder H] [Fintype H]
    {g : Grid V C T} {h : Grid W H T}

attribute [local instance high] regionEq


variable {s t : ℕ} (D : g.Setting s) (E : h.Setting t)
    (hc : Function.Injective D.c) (hd : Function.Injective E.c)
    (hg : Function.Surjective g.tag) (hh : Function.Surjective h.tag) (x : T → K)


open Rect Bridge Cumulative

theorem simple_rectangle_at (hr : Rectangular g) (d : Edge T) (m : ℕ) :
    SimpleAt D (pair d) m := by
  obtain ⟨A⟩ := Rect.realize (hr d.val.1)
  obtain ⟨B⟩ := Rect.realize (hr d.val.2)
  intro a ha
  rw [at_one, pair_at_one, singleton_value A, singleton_value B]
  exact rectangles A.height B.height A.positive B.positive ha

theorem simple_rectangle (hr : Rectangular g) : ∀ d, Simple D d :=
  fun d => simple_rectangle_at D hr d _

include hg hh in
/-- Only one of the two tuples is required to consist of rectangles. -/
theorem rectangular_reconstruction (he : SameSingles D E) (hp : SamePairs D E)
    (hr : Rectangular h) (p : T → Prop) (m : ℕ) : D.llt p m = E.llt p m :=
  reconstruct D E hg hh p he hp (simple_rectangle E hr) m

include hg hh in
theorem rectangular_comparison (he : SameSingles D E) (hr : Rectangular h)
    (hp : ∀ d, Order D E d) (p : T → Prop) (m : ℕ) :
    Difference (Fintype.card (g.Region p)) 1 (D.llt p m) (E.llt p m) :=
  compare_powers D E hg hh he (simple_rectangle E hr) hp p m

include hg hh in
theorem rectangular_cumulant (B : h.Setting s) (hc : D.c = B.c)
    (he : SameSingles D B) (hr : Rectangular h)
    (hp : ∀ d, Order D B d)
    (hb : ∀ d : Edge T, D.c d.val.1 = D.c d.val.2 → Order B D d) (m : ℕ) :
    Difference (Fintype.card V) 0 (D.cumulant m) (B.cumulant m) :=
  cumulant D B hc hg hh he (simple_rectangle B hr) hp hb m

end Motion

end Collisions

end
end CommutingLifts
