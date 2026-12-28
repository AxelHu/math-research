module
public import CommutingLifts.CollisionsDetect

/-!
# Equivariant isomorphism from the finite Schur tests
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


/-- Equivariant isomorphisms specified by two inverse linear maps. -/
structure Iso (ρ : Perm V →* Module.End K A) (τ : Perm V →* Module.End K B) where
  fwd : A →ₗ[K] B
  inv : B →ₗ[K] A
  ht : fwd ∈ hom ρ τ
  hi : inv ∈ hom τ ρ
  left : ∀ x, inv (fwd x) = x
  right : ∀ x, fwd (inv x) = x

namespace Iso
omit [Fintype V] [Module.Finite K A] [Module.Finite K B] [Module.Finite K M]
    [Module.Finite K Z] in
theorem bijective (F : Iso ρ τ) : Function.Bijective F.fwd :=
  ⟨Function.LeftInverse.injective F.left,Function.RightInverse.surjective F.right⟩

def refl (ρ : Perm V →* Module.End K A) : Iso ρ ρ where
  fwd := LinearMap.id
  inv := LinearMap.id
  ht := id_mem _
  hi := id_mem _
  left _ := rfl
  right _ := rfl

def join (S : Virtual.Split ρ μ) (T : Virtual.Split τ ζ)
    (F : Iso μ ζ) (Q : Iso S.rest T.rest) : Iso ρ τ where
  fwd := (T.i.comp F.fwd).comp S.p + (T.k.comp Q.fwd).comp S.q
  inv := (S.i.comp F.inv).comp T.p + (S.k.comp Q.inv).comp T.q
  ht := (hom ρ τ).add_mem (comp_mem (comp_mem T.hi F.ht) S.hp)
    (comp_mem (comp_mem T.hk Q.ht) S.hq)
  hi := (hom τ ρ).add_mem (comp_mem (comp_mem S.hi F.hi) T.hp)
    (comp_mem (comp_mem S.hk Q.hi) T.hq)
  left x := by
    simp only [LinearMap.comp_apply,LinearMap.add_apply,map_add,T.pi,T.pk,T.qi,T.qk,
      map_zero,zero_add,add_zero,F.left,Q.left,S.recover]
  right y := by
    simp only [LinearMap.comp_apply,LinearMap.add_apply,map_add,S.pi,S.pk,S.qi,S.qk,
      map_zero,zero_add,add_zero,F.right,Q.right,T.recover]

omit [Fintype V] [Module.Finite K A] [Module.Finite K B] [Module.Finite K M]
    [Module.Finite K Z] in
theorem join_i (S : Virtual.Split ρ μ) (T : Virtual.Split τ ζ)
    (F : Iso μ ζ) (Q : Iso S.rest T.rest) (x : M) :
    (join S T F Q).fwd (S.i x) = T.i (F.fwd x) := by
  simp only [join,LinearMap.comp_apply,LinearMap.add_apply,S.pi,S.qi,map_zero,add_zero]

end Iso

variable [CharZero K]

omit [CharZero K] in
theorem zero_test (ρ : Perm V →* Module.End K A) [Subsingleton A] (a : Fin n → ℕ) :
    score ρ a = 0 := by
  rw [score,young_formula]
  simp [pairing,finrank_zero_of_subsingleton]

theorem classify {A B : Type*}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [Module.Finite K A] [Module.Finite K B]
    (ρ : Perm V →* Module.End K A) (τ : Perm V →* Module.End K B)
    (hn : Fintype.card V ≤ n)
    (h : ∀ a : Fin n → ℕ, Antitone a → score ρ a = score τ a) :
    Nonempty (Iso ρ τ) := by
  rcases subsingleton_or_nontrivial A with hs|hs
  · rcases subsingleton_or_nontrivial B with ht|ht
    · exact ⟨⟨0,0,Submodule.zero_mem _,Submodule.zero_mem _,
        fun _ => Subsingleton.elim _ _,fun _ => Subsingleton.elim _ _⟩⟩
    · obtain ⟨a,ha,hp⟩ := detect τ hn
      rw [← h a ha,zero_test] at hp
      exact (lt_irrefl _ hp).elim
  · obtain ⟨a,ha,hp⟩ := detect ρ hn
    have he := component ha hp (show 0 < score τ a by rwa [← h a ha])
    obtain ⟨f,hf,hne⟩ := exists_nonzero he
    obtain ⟨j,hj,e⟩ := splitting hf
    let S := domain hf hj e
    let T := codomain hf hj e
    have : Nontrivial f.range := Submodule.nontrivial_iff_ne_bot.mpr
      (mt LinearMap.range_eq_bot.mp hne)
    have hh (b : Fin n → ℕ) (hb : Antitone b) : score S.rest b = score T.rest b := by
      have hst := h b hb
      rw [split_score S,split_score T] at hst
      exact add_left_cancel hst
    have hd := S.decrease
    obtain ⟨Q⟩ := classify S.rest T.rest hn hh
    exact ⟨Iso.join S T (Iso.refl _) Q⟩
termination_by finrank K A
decreasing_by exact hd

end Types

end Collisions

end
end CommutingLifts
