module
public import PriceParity.ProbeCount

@[expose] public section

/-!
# Invariance under independent invertible transfers

For one direction apply the forward pair to the probe. The reverse
injection uses the adjoint pair and does not require the two maps to
be inverses of one another.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable {q a b : Code K I} {s : Set (Defect q)}

lemma Probe.inject {e : a.space →ₗ[K] b.space} {d : b.space →ₗ[K] a.space}
    (he : Function.Injective e) (hd : Function.Surjective d)
    (F : Probe L q a → Probe L q b)
    (h₁ : ∀ p, (F p).into = e.comp p.into)
    (h₂ : ∀ p, (F p).back = p.back.comp d) :
    probes L q a s ≤ probes L q b s := by
  have hf : Function.Injective F := by
    intro p r h
    apply Probe.ext
    · apply LinearMap.ext
      intro x
      apply he
      exact LinearMap.congr_fun ((h₁ p).symm.trans ((congrArg into h).trans (h₁ r))) x
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := hd x
    exact LinearMap.congr_fun ((h₂ p).symm.trans ((congrArg back h).trans (h₂ r))) y
  have hh (p : Probe L q a) (z : Defect q) (h : p.has z) : (F p).has z := by
    cases z with
    | inl x => rw [has,h₁,LinearMap.comp_apply,h,map_zero]
    | inr P =>
      rw [has,h₂]
      exact fun x => h (d x)
  exact Nat.card_le_card_of_injective
    (fun p : {p : Probe L q a // ∀ z ∈ s, p.has z} =>
      (⟨F p,fun z hz => hh p z (p.property z hz)⟩ :
        {p : Probe L q b // ∀ z ∈ s, p.has z}))
    (fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)))

theorem probes_eq {e : a.space →ₗ[K] b.space} {d : b.space →ₗ[K] a.space}
    {t : I → b.space} (h : Transfer L a.phase (translate b.phase t) e d)
    (he : Function.Bijective e) (hd : Function.Bijective d) :
    probes L q a s = probes L q b s :=
  le_antisymm
    (Probe.inject he.1 hd.2 (fun p => p.send e d h) (fun _ => rfl) (fun _ => rfl))
    (Probe.inject hd.1 he.2 (fun p => p.pullback e d h) (fun _ => rfl) (fun _ => rfl))

theorem probes_affine (h : AffineEq L a.phase b.phase) : probes L q a s = probes L q b s := by
  obtain ⟨e,t,he⟩ := h
  exact probes_eq (full_transfer e he) e.bijective e.symm.bijective

theorem probes_match {x : States L} (h : MatchAt x a b) : probes L q a s = probes L q b s := by
  obtain ⟨c,d,e,t,_,he,hp,hk⟩ := h
  exact probes_eq (blocks_main e he) hp hk


end
end PhasePrices.Parity
