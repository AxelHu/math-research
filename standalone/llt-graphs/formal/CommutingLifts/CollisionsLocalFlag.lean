module
public import CommutingLifts.CollisionsRecognize
public import CommutingLifts.CollisionsContract

/-!
# Unweighted multiplicity and support tests force simultaneous pair inclusions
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


open Bridge Cumulants.Alternant Cumulative

/-- A finite-alphabet test of the ungraded pair representation. -/
def SimpleAt (p : T → Prop) (m : ℕ) :=
  ∀ a : Fin m → ℕ, Antitone a → (schurCoeff a (D.llt p m)).eval 1 ≤ 1

/-- Every type appearing by this degree on the left appears on the right. -/
def LaterAt (p : T → Prop) (m : ℕ) :=
  ∀ (n : ℕ) (a : Fin m → ℕ), Antitone a →
    0 < through n (schurCoeff a (D.llt p m)) → 0 < through n (schurCoeff a (E.llt p m))

def Simple (d : Edge T) := SimpleAt D (pair d) (Fintype.card (g.Region (pair d)))
def Later (d : Edge T) := LaterAt D E (pair d) (Fintype.card (h.Region (pair d)))

include hc hd in
theorem local_flag [CharZero K] (hx : Function.Injective x) (p : T → Prop)
    {π : Part s} {ρ : Part t} (hπ : Joined p D π) (hρ : Joined p E ρ)
    (e : g.Region p ≃ h.Region p) {m : ℕ} (hn : Fintype.card (g.Region p) ≤ m)
    (hm : SimpleAt E p m) (hp : LaterAt D E p m)
    {M : Motion (g.Region p) (h.Region p) K} {w : g.Region p → L} (hw : Function.Injective w)
    (hf : Carries (M.onWords L) (fixedSpace (restrict p D) (x ∘ Subtype.val) L)
      (fixedSpace (restrict p E) (x ∘ Subtype.val) L)) (n : ℕ) :
    Carries (M.onWords L) (atMost (restrict p D) π (x ∘ Subtype.val) L n)
      (atMost (restrict p E) ρ (x ∘ Subtype.val) L n) := by
  have h1 := inj p D hc
  have h2 := inj p E hd
  have hv := reduce h1 h2 hw hf e
  refine promote (M := M) (e := e) h1 h2 ?_ L
  apply recognize (stable _ h1 π _ n) (stable _ h2 ρ _ n) (stable _ h2 ⊥ _ 0)
    (levels_bot _ _ h2 _ _ _) hn
  · intro a ha
    exact (local_ungraded p E ρ hd hρ hx a).symm.trans_le (hm a ha)
  · intro a ha
    have h := hp n a ha
    rw [local_score p D π hc hπ hx,local_score p E ρ hd hρ hx] at h
    exact h
  · exact fun _ hu => hv (levels_bot _ _ h1 _ _ _ hu)

include hc hd hg hh in
theorem pair_section [CharZero K] (hx : Function.Injective x)
    (e : V ≃ W) (he : ∀ i, h.tag (e i) = g.tag i)
    {M : Motion V W K} (ht : Tagged g h M) (d : Edge T)
    (hm : Simple E d) (hp : Later D E d) (n : ℕ)
    (hM : Carries (M.onWords V) (fixedSpace D x V) (fixedSpace E x V))
    {f : Word (g.Region (pair d)) V → K}
    {k : Word (g.Region (Outside (pair d))) V → K}
    (hf : f ∈ two D x d V n)
    (hk : k ∈ fixedSpace (restrict (Outside (pair d)) D) (x ∘ Subtype.val) V) :
    OnPair E x d n (M.onWords V *ᵥ times g (pair d) f k) := by
  intro y
  let u := inside (pair d) e he
  rw [contraction _ ht]
  exact local_flag D E hc hd x hx _ (joined_pair D d) (joined_pair E d) u
    (Fintype.card_congr u).le hm hp Subtype.val_injective
    (contract_separated _ ht k y hc hd hg hh hk hM) n hf

end Motion

end Collisions

end
end CommutingLifts
