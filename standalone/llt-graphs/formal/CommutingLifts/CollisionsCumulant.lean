module
public import CommutingLifts.CollisionsProfiles
public import CommutingLifts.CollisionsTopDifference

/-!
# Schur-positive differences of the two actual normalized LLT cumulants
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


open Bridge
variable {s : ℕ} (D : g.Setting s) (E : h.Setting s)


open Cumulative

variable (hc : D.c = E.c) (hg : Function.Surjective g.tag) (hh : Function.Surjective h.tag)
    (he : SameSingles D E) (hm : ∀ d, Simple E d)

theorem joins_spread (π : Part s) (d : Edge T) :
    joins (separate D).c (spread D π) d ↔ joins D.c π d := relate D π _ _

include he in
theorem pair_size (d : Edge T) :
    Fintype.card (g.Region (pair d)) = Fintype.card (h.Region (pair d)) :=
  Fintype.card_congr (inside (pair d) (glue (matching D E he)) (glue_tag (matching D E he)))

include hg hh he hm in
theorem simple_both (d : Edge T) : Simple D d := by
  rw [Simple,pair_size D E he]
  exact transfer_simple D E hg hh he _ (hm d)

variable {D E} (A : Alignment (separate D) (separate E) (pointQ T))

include hc hg hh hm in
theorem forward_color (hp : ∀ d, Later D E d) (π : Part s) : Moves D E A.P π := by
  apply A.send (separate_inj D) (separate_inj E) hg hh (pointQ_inj T)
  intro d hj
  have hh := (joins_spread E π d).mp hj
  rw [← hc] at hh
  exact ⟨(joins_spread D π d).mpr hh,hm d,hp d⟩

include hc hg hh he hm in
theorem back_color (hb : ∀ d : Edge T, D.c d.val.1 = D.c d.val.2 → Later E D d) :
    Moves E D A.reverse.P ⊥ := by
  apply A.reverse.send (separate_inj E) (separate_inj D) hh hg (pointQ_inj T)
  intro d hj
  have hy : D.c d.val.1 = D.c d.val.2 := (joins_spread D ⊥ d).mp hj
  refine ⟨(joins_spread E ⊥ d).mpr ?_,simple_both D E hg hh he hm d,hb d hy⟩
  rw [← hc]
  exact hy

variable (D E)

include hc hg hh he hm in
theorem compare_colored (hp : ∀ d, Later D E d)
    (hb : ∀ d : Edge T, D.c d.val.1 = D.c d.val.2 → Later E D d) (m : ℕ) :
    Difference (Fintype.card V) 0 (D.cumulant m) (E.cumulant m) := by
  obtain ⟨A⟩ := align _ _ (separate_inj D) (separate_inj E) hg hh _ (pointQ_inj T)
    (matching D E he) he
  let F : Arrow D E ℚ := ⟨A.P,hc,forward_color hc hg hh hm A hp⟩
  have hu : F.matrix * A.reverse.P = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec]
    exact A.right _
  exact F.positive A.e (equivariant A.e A.iso.forward) (back_color hc hg hh he hm A hb) hu m

include hc hg hh he hm in
/-- The exponent formulation. Inside each color the reverse comparison
is required as well; there is no surjectivity requirement on the coloring. -/
theorem cumulant (hp : ∀ d, Order D E d)
    (hb : ∀ d : Edge T, D.c d.val.1 = D.c d.val.2 → Order E D d) (m : ℕ) :
    Difference (Fintype.card V) 0 (D.cumulant m) (E.cumulant m) :=
  compare_colored D E hc hg hh he hm (fun d => ordered D E hg hh he d (hm d) (hp d))
    (fun d ht => ordered E D hh hg (fun i n => (he i n).symm) d
      (simple_both D E hg hh he hm d) (hb d ht)) m

end Motion

end Collisions

end
end CommutingLifts
