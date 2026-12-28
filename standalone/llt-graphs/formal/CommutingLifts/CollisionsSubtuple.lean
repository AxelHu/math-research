module
public import CommutingLifts.CollisionsNestedLLT
public import CommutingLifts.CollisionsCard

/-!
# Reconstruction and divided differences of the actual shifted LLT polynomials on all subtuples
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


open Bridge Blocks

variable (p : T → Prop)

theorem same_restricted (he : SameSingles D E) :
    SameSingles (restrict p D) (restrict p E) := by
  intro i m
  rw [nested_site,nested_site,he]

theorem simple_restricted (hm : ∀ d, Simple E d) :
    ∀ d, Simple (restrict p E) d := by
  intro d
  rw [Simple,Fintype.card_congr (pairSites h p d)]
  intro a ha
  rw [nested_pair]
  exact hm (forget d) a ha

theorem later_restricted (hp : ∀ d, Later D E d) :
    ∀ d, Later (restrict p D) (restrict p E) d := by
  intro d
  rw [Later,Fintype.card_congr (pairSites h p d)]
  intro n a ha
  rw [nested_pair,nested_pair]
  exact hp (forget d) n a ha

include hg hh in
/-- The divided difference is positive on every subtuple, including
the empty subtuple and alphabets too small for a full tableau. -/
theorem comparison (he : SameSingles D E) (hm : ∀ d, Simple E d) (hp : ∀ d, Later D E d)
    (m : ℕ) :
    Cumulative.Difference (Fintype.card (g.Region p)) 1 (D.llt p m) (E.llt p m) := by
  have hs := same_restricted D E p he
  rw [← local_character p D ⊤ (joined_top p D),← local_character p E ⊤ (joined_top p E)]
  exact top_difference _ _ (part_onto g p hg) (part_onto h p hh)
    (matching _ _ hs) hs (simple_restricted E p hm) (later_restricted D E p hp) m

def SamePairs := ∀ d : Edge T, ∀ m, D.llt (pair d) m = E.llt (pair d) m

theorem same_later (he : SamePairs D E) : ∀ d, Later D E d := by
  intro d n a _
  rw [he d]
  exact id

theorem same_simple (he : SamePairs D E) (hm : ∀ d, Simple E d) : ∀ d, Simple D d := by
  intro d
  rw [Simple,card_match D E _ (he d)]
  intro a ha
  rw [he d]
  exact hm d a ha

include hg hh in
/-- Polynomial data on only one and two pieces determine all subtuples.
Matching sizes and simplicity on the other side are conclusions. -/
theorem reconstruct (he : SameSingles D E) (hp : SamePairs D E)
    (hm : ∀ d, Simple E d) (m : ℕ) : D.llt p m = E.llt p m := by
  have hs := same_restricted D E p he
  rw [← local_character p D ⊤ (joined_top p D),← local_character p E ⊤ (joined_top p E)]
  exact top_equal _ _ (part_onto g p hg) (part_onto h p hh)
    (matching _ _ hs) hs (simple_restricted E p hm)
    (later_restricted D E p (same_later D E hp))
    (simple_restricted D p (same_simple D E hp hm))
    (later_restricted E D p (same_later E D (fun d n => (hp d n).symm))) m

end Motion

end Collisions

end
end CommutingLifts
