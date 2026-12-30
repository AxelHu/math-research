module
public import PriceParity.Convolve

@[expose] public section

/-!
# Recovering a bijective affine comparison from the distributions

Use the source phase class itself as the event. Inclusion-exclusion
over all nonzero source vectors recovers the number of injective
realizations. Reverse the roles to force the dimensions to agree.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable {q a b : Code K I}

abbrev Realizations (L : J → I → K) (q a : Code K I) :=
  {p : Samples q a ∅ // sample L p = cls L q.phase}

def killed (p : Realizations L q a) (v : Vectors q) : Prop := p.val.val.1 v.val = 0

def constrained (L : J → I → K) (q a : Code K I) (s : Set (Vectors q)) :
    {p : Realizations L q a // ∀ v ∈ s, killed p v} ≃
      {p : Samples q a s // sample L p = cls L q.phase} where
  toFun p := ⟨⟨p.val.val.val,p.property⟩,p.val.property⟩
  invFun p := ⟨⟨⟨p.val.val,fun _ h => h.elim⟩,p.property⟩,p.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma realized_count [DecidableEq (Values L q.space)] (a : Code K I) (s : Set (Vectors q)) :
    distribution L q a s (fun x => if x = cls L q.phase then 1 else 0) =
      (Nat.card {p : Realizations L q a // ∀ v ∈ s, killed p v} : ℤ) := by
  rw [Nat.card_congr (constrained L q a s),Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact sum_boole _ _

def realization_id (L : J → I → K) (q : Code K I) : Realizations L q q := by
  let p : Samples q q ∅ := ⟨(LinearMap.id,0),fun _ h => h.elim⟩
  refine ⟨p,?_⟩
  have hh : sampleRoute L p = identity L := by
    apply Subtype.ext
    funext w i
    exact add_zero (w i)
  rw [sample,hh,val_id]

lemma realization_inj
    (h : ∀ (s : Set (Vectors q)) k, distribution L q q s k = distribution L q a s k) :
    ∃ (T : q.space →ₗ[K] a.space) (t : I → a.space), Function.Injective T ∧
      cls L q.phase = cls L (affine a.phase T t) := by
  classical
  have hh (s : Set (Vectors q)) :
      Nat.card {p : Realizations L q q // ∀ v ∈ s, killed p v} =
      Nat.card {p : Realizations L q a // ∀ v ∈ s, killed p v} := by
    have ht := h s (fun x => if x = cls L q.phase then 1 else 0)
    rw [realized_count,realized_count] at ht
    exact Int.ofNat_inj.mp ht
  have he := no_defects (killed (L := L) (q := q) (a := q))
    (killed (L := L) (q := q) (a := a)) hh
  have : Nonempty {p : Realizations L q q // ∀ v, ¬ killed p v} :=
    ⟨realization_id L q,fun v => v.property⟩
  have hp := Nat.card_pos (α := {p : Realizations L q q // ∀ v, ¬ killed p v})
  rw [he] at hp
  obtain ⟨⟨p,hp'⟩⟩ := (Nat.card_pos_iff.mp hp).1
  refine ⟨p.val.val.1,p.val.val.2,?_,p.property.symm⟩
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  exact show x = 0 from by_contra fun hn => hp' ⟨x,hn⟩ hx

theorem recover_comparison (h : ∀ (q : Code K I) (s : Set (Vectors q)) k,
    distribution L q a s k = distribution L q b s k) : AffineEq L a.phase b.phase := by
  obtain ⟨T,t,ht,he⟩ := realization_inj (h a)
  obtain ⟨S,_,hs,_⟩ := realization_inj (fun s k => (h b s k).symm)
  have hc := le_antisymm (Nat.card_le_card_of_injective T ht)
    (Nat.card_le_card_of_injective S hs)
  exact ⟨LinearEquiv.ofBijective T ((Nat.bijective_iff_injective_and_card _).mpr ⟨ht,hc⟩),t,he⟩

theorem hyper_cancel (L : J → I → K) : HyperCancel L := by
  intro c hc x y h
  rw [add_comm,add_comm (hyp L c)] at h
  induction x using state_induction with
  | h a =>
    induction y using state_induction with
    | h b =>
      change code L (a.sum c.plane) = code L (b.sum c.plane) at h
      rw [code_eq] at h ⊢
      exact recover_comparison fun _ => distribution_cancel hc h


end
end PhasePrices.Parity
