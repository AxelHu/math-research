module
public import CommutingLifts.CollisionsQuotient

/-!
# Comparison of complete tuples, with no hypothesis on the original coloring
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


open Bridge

/-- Use one distinct label per diagram, leaving the extra zero label unused. -/
def separate : g.Setting (Fintype.card T) where
  c i := some (Fintype.equivFin T i)
  b := D.b
  ok := D.ok

theorem separate_inj : Function.Injective (separate D).c := by
  intro i j h
  exact (Fintype.equivFin T).injective (Option.some.inj h)

def pointQ (T : Type*) [Fintype T] (i : T) : ℚ := ((Fintype.equivFin T i).val : ℚ)

omit [LinearOrder T] in
theorem pointQ_inj (T : Type*) [Fintype T] : Function.Injective (pointQ T) := by
  intro i j h
  exact (Fintype.equivFin T).injective (Fin.ext (Nat.cast_injective (R := ℚ) h))

theorem separate_llt (p : T → Prop) (m : ℕ) : (separate D).llt p m = D.llt p m := rfl

theorem separate_top (m : ℕ) : character (separate D) ⊤ m = character D ⊤ m := by
  rw [character,character]
  refine congrArg Alternant.enumerate (funext fun v => ?_)
  simp [Grid.Setting.value,Grid.Setting.total,separate]

theorem whole_llt (m : ℕ) : character D ⊤ m = D.llt (fun _ => True) m := by
  let _ : Unique (Quotient (⊤ : Part s)) :=
    ⟨⟨Quotient.mk _ none⟩,fun x => Quotient.inductionOn x (fun i =>
      show Quotient.mk (⊤ : Part s) i = Quotient.mk _ none from Quotient.sound trivial)⟩
  rw [Regular.product,Fintype.prod_unique]
  have he : D.inBlock ⊤ default = fun _ => True :=
    funext fun _ => propext (iff_true_intro (Subsingleton.elim _ _))
  rw [he]

include hg hh in
/-- Any powers on a tuple can be compared before merging its colors.
The first tuple has the later filtration degrees. -/
theorem top_difference (f : Matching g h) (he : SameSingles D E)
    (hm : ∀ d, Simple E d) (hp : ∀ d, Later D E d) (m : ℕ) :
    Cumulative.Difference (Fintype.card V) 1 (character D ⊤ m) (character E ⊤ m) := by
  let X := pointQ T
  have hx := pointQ_inj T
  have hi := separate_inj D
  have hj := separate_inj E
  obtain ⟨A⟩ := align _ _ hi hj hg hh X hx f he
  rw [← separate_top D,← separate_top E]
  exact A.divide hi hj hx (A.send hi hj hg hh hx ⊤ ⊤ (fun d _ => ⟨trivial,hm d,hp d⟩)) m

include hg hh in
theorem top_equal (f : Matching g h) (he : SameSingles D E)
    (hm : ∀ d, Simple E d) (hp : ∀ d, Later D E d) (hn : ∀ d, Simple D d)
    (hq : ∀ d, Later E D d) (m : ℕ) : character D ⊤ m = character E ⊤ m := by
  have hx := pointQ_inj T
  have hi := separate_inj D
  have hj := separate_inj E
  obtain ⟨A⟩ := align _ _ hi hj hg hh _ hx f he
  rw [← separate_top D,← separate_top E]
  exact A.equal hi hj hx (A.send hi hj hg hh hx ⊤ ⊤ (fun d _ => ⟨trivial,hm d,hp d⟩))
    (A.reverse.send hj hi hh hg hx ⊤ ⊤ (fun d _ => ⟨trivial,hn d,hq d⟩)) m

end Motion

end Collisions

end
end CommutingLifts
