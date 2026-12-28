module
public import CommutingLifts.CollisionsPowers
public import CommutingLifts.CollisionsSubtuple

/-!
# Every new pair degree moves weakly later: comparison in the formulation by exponents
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


open Bridge Cumulants.Alternant Cumulative Polynomial

theorem cumulative_positive (p : T → Prop) {m : ℕ} (a : Fin m → ℕ) (ha : Antitone a) :
    (∀ n, 0 ≤ through n (schurCoeff a (D.llt p m))) ∧
    Monotone (fun n => through n (schurCoeff a (D.llt p m))) := by
  let Q := restrict p (separate D)
  let x := pointQ T ∘ (Subtype.val : Subtype p → T)
  have hi := separate_inj D
  have hj := inj p _ hi
  have he := fun n => local_score p (separate D) ⊤ hi (joined_top p _) (pointQ_inj T) n a
  change (∀ n, 0 ≤ through n (schurCoeff a ((separate D).llt p m))) ∧
    Monotone (fun n => through n (schurCoeff a ((separate D).llt p m)))
  simp_rw [he]
  refine ⟨fun _ => Types.positive _ ha,?_⟩
  intro i j hij
  have h : piece Q ⊤ x i ≤ piece Q ⊤ x j := levels_mono Q _ ⊤ x hij
  exact Types.embedding (subaction (stable _ hj ⊤ x i) (stable _ hj ⊤ x j) h)
    (Submodule.inclusion_injective _) ha

theorem simple_power (p : T → Prop) {m : ℕ} (hm : SimpleAt D p m)
    (a : Fin m → ℕ) (ha : Antitone a) :
    schurCoeff a (D.llt p m) = 0 ∨ ∃ k : ℕ, schurCoeff a (D.llt p m) = X ^ k := by
  have hv := cumulative_positive D p a ha
  exact pure_test _ hv.1 hv.2 (hm a ha)

include hg hh in
theorem ungraded (he : SameSingles D E) (p : T → Prop)
    {m : ℕ} {a : Fin m → ℕ} (ha : Antitone a) :
    (schurCoeff a (D.llt p m)).eval 1 = (schurCoeff a (E.llt p m)).eval 1 := by
  have hs := same_restricted D E p he
  have hx := pointQ_inj (Subtype p)
  have hi := inj p _ (separate_inj D)
  have hj := inj p _ (separate_inj E)
  obtain ⟨A⟩ := align _ _ hi hj (part_onto g p hg) (part_onto h p hh) _ hx
    (matching _ _ hs) hs
  rw [← separate_llt D,← separate_llt E,← local_character p _ ⊤ (joined_top p _),
    ← local_character p (separate E) ⊤ (joined_top p _)]
  exact le_antisymm (A.final_bound hi hj hx ha ⊤ ⊤) (A.reverse.final_bound hj hi hx ha ⊤ ⊤)

include hg hh in
theorem transfer_simple (he : SameSingles D E) (p : T → Prop)
    {m : ℕ} (hm : SimpleAt E p m) : SimpleAt D p m :=
  fun a ha => (ungraded D E hg hh he p ha).trans_le (hm a ha)

def Order (d : Edge T) :=
  ∀ a : Fin (Fintype.card (h.Region (pair d))) → ℕ, Antitone a →
    Powers (schurCoeff a (D.llt (pair d) _)) (schurCoeff a (E.llt (pair d) _))

include hg hh in
theorem ordered (he : SameSingles D E) (d : Edge T) (hm : Simple E d) (hp : Order D E d) :
    Later D E d := by
  intro n a ha
  exact from_powers (ungraded D E hg hh he _ ha)
    (simple_power D _ (transfer_simple D E hg hh he _ hm) a ha)
    (simple_power E _ hm a ha) (hp a ha) n

include hg hh in
/-- In the exponent formulation of the comparison theorem. -/
theorem compare_powers (he : SameSingles D E) (hm : ∀ d, Simple E d) (hp : ∀ d, Order D E d)
    (p : T → Prop) (m : ℕ) :
    Difference (Fintype.card (g.Region p)) 1 (D.llt p m) (E.llt p m) :=
  comparison D E hg hh p he hm (fun d => ordered D E hg hh he d (hm d) (hp d)) m

end Motion

end Collisions

end
end CommutingLifts
