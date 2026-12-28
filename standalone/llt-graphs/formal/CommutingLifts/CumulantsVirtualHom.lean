module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Equivariant morphisms and their dimensions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace Virtual

open Module

variable {K G A B D Z M : Type*} [Field K] [Group G]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup D] [Module K D] [AddCommGroup M] [Module K M]
    [AddCommGroup Z] [Module K Z]


variable (ρ : G →* Module.End K A) (τ : G →* Module.End K B)
    (ν : G →* Module.End K D) (ζ : G →* Module.End K Z) (μ : G →* Module.End K M)

/-- Linear maps commuting with the two actions. The two spaces may live
in different universes. -/
def hom : Submodule K (A →ₗ[K] B) where
  carrier := {f | ∀ g x, f (ρ g x) = τ g (f x)}
  zero_mem' := by simp
  add_mem' := by
    intro f t hf ht g x
    rw [LinearMap.add_apply, LinearMap.add_apply, hf g, ht g, map_add]
  smul_mem' := by
    intro a f hf g x
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hf g, map_smul]

theorem mem_hom {f : A →ₗ[K] B} :
    f ∈ hom ρ τ ↔ ∀ g x, f (ρ g x) = τ g (f x) := Iff.rfl

/-- The integer-valued pairing of two actual representations. -/
def pairing : ℤ := finrank K (hom ρ τ)

theorem pairing_nonneg : 0 ≤ pairing ρ τ := Int.natCast_nonneg _

theorem id_mem : LinearMap.id ∈ hom ρ ρ := fun _ _ => rfl

variable {ρ τ ν}

theorem comp_mem {f : B →ₗ[K] D} {t : A →ₗ[K] B} (hf : f ∈ hom τ ν) (ht : t ∈ hom ρ τ) :
    f.comp t ∈ hom ρ ν := by
  intro g x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,ht g,hf g]

theorem exists_nonzero (h : 0 < pairing ρ τ) :
    ∃ f : A →ₗ[K] B, f ∈ hom ρ τ ∧ f ≠ 0 := by
  rcases subsingleton_or_nontrivial (hom ρ τ) with hs | hn
  · rw [pairing, finrank_eq_zero_of_subsingleton] at h
    exact (lt_irrefl _ h).elim
  · obtain ⟨f,hf⟩ := exists_ne (0 : hom ρ τ)
    exact ⟨f.val,f.property, fun e => hf (Subtype.ext e)⟩

variable [FiniteDimensional K A]

theorem pairing_pos [FiniteDimensional K B] {f : A →ₗ[K] B}
    (hf : f ∈ hom ρ τ) (hn : f ≠ 0) : 0 < pairing ρ τ := by
  have : Nontrivial (hom ρ τ) :=
    ⟨⟨⟨f,hf⟩,0,fun e => hn (congrArg Subtype.val e)⟩⟩
  exact Int.natCast_pos.mpr finrank_pos

theorem self_pos (h : 0 < pairing ρ τ) : 0 < pairing ρ ρ := by
  obtain ⟨f,_,hf⟩ := exists_nonzero h
  apply pairing_pos (id_mem ρ)
  intro e
  apply hf
  ext x
  have hx : x = 0 := DFunLike.congr_fun e x
  rw [hx,map_zero]
  rfl

theorem zero_source (h : pairing ρ ρ = 0) : pairing ρ τ = 0 := by
  have := pairing_nonneg ρ τ
  by_contra hn
  exact (ne_of_gt (self_pos (lt_of_le_of_ne this (Ne.symm hn)))) h

/-- Restriction of an action to any invariant submodule. -/
def restrict (ρ : G →* Module.End K A) (U : Submodule K A)
    (h : ∀ g x, x ∈ U → ρ g x ∈ U) : G →* Module.End K U where
  toFun g := (ρ g).restrict (h g)
  map_one' := by
    ext x
    change ρ 1 x.val = x.val
    rw [map_one,one_apply_eq_self]
  map_mul' g t := by
    ext x
    change ρ (g * t) x.val = ρ g (ρ t x.val)
    rw [map_mul,mul_apply_eq_comp]

end Virtual
end Cumulants

end
end CommutingLifts
