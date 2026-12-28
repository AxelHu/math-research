module
public import CommutingLifts.CollisionsIso

/-!
# Multiplicity-free recognition inside a fixed representation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Virtual Cumulants.Alternant Module Equiv Finset
open scoped Classical
namespace Types

variable {V K A B M Z : Type*} [Fintype V] [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup M] [Module K M] [AddCommGroup Z] [Module K Z]
    [Module.Finite K A] [Module.Finite K B] [Module.Finite K M] [Module.Finite K Z]
    {ρ : Perm V →* Module.End K A} {τ : Perm V →* Module.End K B}
    {μ : Perm V →* Module.End K M} {ζ : Perm V →* Module.End K Z}
    {n : ℕ} {a : Fin n → ℕ}


variable [CharZero K]

omit [Module.Finite K A] [Module.Finite K B] in
/-- Split off a prescribed embedding, keeping its original inclusion. -/
theorem retract {i : B →ₗ[K] A} (hi : i ∈ hom τ ρ) (he : Function.Injective i) :
    ∃ S : Virtual.Split ρ τ, S.i = i := by
  obtain ⟨j,hj,e⟩ := splitting hi
  exact ⟨⟨j,i,hj,hi,fun y => he (e y)⟩,rfl⟩

/-- Fit a chosen summand isomorphism into an ambient isomorphism. -/
theorem extend_iso (hn : Fintype.card V ≤ n)
    (S : Virtual.Split ρ μ) (T : Virtual.Split τ ζ)
    (hm : ∀ a : Fin n → ℕ, Antitone a → score μ a = score ζ a)
    (ha : ∀ a : Fin n → ℕ, Antitone a → score ρ a = score τ a) :
    ∃ F : Iso ρ τ, (∀ x, ∃ y, F.fwd (S.i x) = T.i y) ∧
      ∀ y, ∃ x, F.inv (T.i y) = S.i x := by
  have hr (a : Fin n → ℕ) (h : Antitone a) : score S.rest a = score T.rest a := by
    have he := ha a h
    rw [split_score S,split_score T,hm a h] at he
    exact add_left_cancel he
  obtain ⟨P⟩ := classify _ _ hn hm
  obtain ⟨Q⟩ := classify _ _ hn hr
  let F := Iso.join S T P Q
  refine ⟨F,fun x => ⟨P.fwd x,Iso.join_i S T P Q x⟩,?_⟩
  intro y
  refine ⟨P.inv y,F.bijective.1 ?_⟩
  rw [F.right,show F.fwd (S.i (P.inv y)) = _ from Iso.join_i S T P Q (P.inv y),P.right]

/-- Support containment suffices. The multiplicity bound is needed
only in the receiving ambient space. -/
theorem contains (hn : Fintype.card V ≤ n)
    (S : Virtual.Split ρ τ)
    (h1 : ∀ a : Fin n → ℕ, Antitone a → score ρ a ≤ 1)
    (h2 : ∀ a : Fin n → ℕ, Antitone a → 0 < score μ a → 0 < score τ a)
    {f : M →ₗ[K] A} (hf : f ∈ hom μ ρ) (x : M) : ∃ y, f x = S.i y := by
  have hk : S.q.comp f = 0 := by
    by_contra he
    have hh := comp_mem S.hq hf
    have : Nontrivial (S.q.comp f).range := Submodule.nontrivial_iff_ne_bot.mpr
      (mt LinearMap.range_eq_bot.mp he)
    obtain ⟨a,ha,hp⟩ := detect (image hh) hn
    have hc := h2 a ha (hp.trans_le (quotient (proj hh) (LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict _)) ha))
    have hd := hp.trans_le (embedding (incl hh) (Submodule.subtype_injective _) ha)
    have hr := h1 a ha
    rw [split_score S] at hr
    omega
  have hv : S.q (f x) = 0 := DFunLike.congr_fun hk x
  have hz := S.recover (f x)
  rw [hv,map_zero,add_zero] at hz
  exact ⟨_,hz.symm⟩

end Types

end Collisions

end
end CommutingLifts
