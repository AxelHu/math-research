import PairedEntropy.Selected
import PairedEntropy.Endpoint

/-! Conditional entropy with an explicit prior and observations that need not retain it. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


variable {Ω A B I J : Type*} [Fintype Ω] (Q : Law Ω)

def bundle (f : Ω → A) (g : Ω → B) (x : Ω) := (f x,g x)

def givenH (f : Ω → A) (g : Ω → B) := increase Q f (bundle f g)

omit [Fintype Ω] in
theorem self_ref (f : Ω → A) : Refines f f := fun _ _ h => h

omit [Fintype Ω] in
theorem first_ref (f : Ω → A) (g : Ω → B) : Refines f (bundle f g) :=
  fun _ _ h => congrArg Prod.fst h

omit [Fintype Ω] in
theorem second_ref (f : Ω → A) (g : Ω → B) : Refines g (bundle f g) :=
  fun _ _ h => congrArg Prod.snd h

omit [Fintype Ω] in
theorem pair_ref {f : Ω → A} {g : Ω → B} {u : Ω → I}
    (h : Refines f u) (k : Refines g u) : Refines (bundle f g) u :=
  fun _ _ e => Prod.ext (h _ _ e) (k _ _ e)

omit [Fintype Ω] in
theorem bundle_ref {f : Ω → A} {g : Ω → B} {u : Ω → I} {v : Ω → J}
    (h : Refines f u) (k : Refines g v) : Refines (bundle f g) (bundle u v) :=
  pair_ref (h.trans (first_ref _ _)) (k.trans (second_ref _ _))

theorem entropy_le {f : Ω → A} {g : Ω → B} (h : Refines f g) :
    entropy Q f ≤ entropy Q g := sub_nonneg.mp (increase_nonneg Q h)

theorem entropy_eq {f : Ω → A} {g : Ω → B} (h : Refines f g) (k : Refines g f) :
    entropy Q f = entropy Q g := le_antisymm (entropy_le Q h) (entropy_le Q k)

theorem givenH_ge (f : Ω → A) (g : Ω → B) : 0 ≤ givenH Q f g :=
  increase_nonneg Q (first_ref f g)

theorem givenH_eq {f : Ω → A} {g : Ω → B} (h : Refines f g) :
    givenH Q f g = increase Q f g := by
  unfold givenH increase
  rw [entropy_eq Q (pair_ref h (self_ref g)) (second_ref f g)]

theorem givenH_mono (f : Ω → A) {g : Ω → B} {u : Ω → I} (h : Refines g u) :
    givenH Q f g ≤ givenH Q f u :=
  sub_le_sub (entropy_le Q (bundle_ref (self_ref f) h)) le_rfl

theorem givenH_chain (f : Ω → A) (g : Ω → B) (u : Ω → I) :
    givenH Q f (bundle g u) = givenH Q f g + givenH Q (bundle f g) u := by
  have e : entropy Q (bundle f (bundle g u)) = entropy Q (bundle (bundle f g) u) :=
    entropy_eq Q (by intro x y; simp [bundle,and_assoc]) (by intro x y; simp [bundle,and_assoc])
  unfold givenH increase
  rw [e]
  ring

theorem givenH_add (f : Ω → A) {g : Ω → B} {u : Ω → I} (h : Refines g u) :
    givenH Q f u = givenH Q f g + givenH Q (bundle f g) u := by
  refine Eq.trans ?_ (givenH_chain Q f g u)
  exact le_antisymm (givenH_mono Q f (second_ref g u))
    (givenH_mono Q f (pair_ref h (self_ref u)))

theorem conditional_atom (f : Ω → A) (g : Ω → B) {x : Ω} (hx : 0 < Q.w x) :
    (Q.fibre f (f x)).massAt (bundle f g) x = (Q.fibre f (f x)).massAt g x := by
  unfold Law.massAt
  rw [← Law.ev_indicator,← Law.ev_indicator]
  refine Law.ev_congr _ ?_
  intro y hy
  simp only [bundle,Prod.mk.injEq,(Q.in_fibre f hx hy).1,true_and]

theorem givenH_info (f : Ω → A) (g : Ω → B) :
    givenH Q f g = Q.ev (info Q f g) := by
  unfold givenH
  rw [increase_eq Q (first_ref f g)]
  exact Q.ev_congr fun x hx => by rw [info,info,conditional_atom Q f g hx]

theorem givenH_fibre [Fintype A] (f : Ω → A) (g : Ω → B) :
    givenH Q f g = Q.ev (fun x => entropy (Q.fibre f (f x)) g) := by
  rw [givenH_info,← Q.ev_conditional f]
  refine Q.ev_congr ?_
  intro x hx
  exact (Q.fibre f (f x)).ev_congr fun y hy => by
    simp only [info,(Q.in_fibre f hx hy).1]

end IrregularPins
