module
public import CommutingLifts.CollisionsScore
public import CommutingLifts.CumulantsSize

/-!
# Intrinsic Young marks under site reindexing and alphabet changes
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


open Stock

section
variable {W : Type*} (ρ : Perm V →* Module.End K A)
    (τ : Perm W →* Module.End K B) (e : V ≃ W)

omit [Module.Finite K A] [Module.Finite K B] [Fintype V] in
theorem transport {f : A ≃ₗ[K] B}
    (hf : ∀ (σ : Perm V) (x : A), f (ρ σ x) = τ (e.permCongr σ) (f x))
    (u : W → Fin n) : Alternant.rank ρ (u ∘ e) = Alternant.rank τ u := by
  have ho (σ : Perm V) : σ ∈ young (u ∘ e) ↔ e.permCongr σ ∈ young u := by
    constructor
    · intro h j
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [permCongr_apply,symm_apply_apply]
      exact h i
    · intro h i
      have hi := h (e i)
      rw [permCongr_apply,symm_apply_apply] at hi
      exact hi
  have hh (x : A) : x ∈ Schur.fixed ρ (young (u ∘ e)) ↔ f x ∈ Schur.fixed τ (young u) := by
    constructor
    · rintro h ⟨σ,hs⟩
      obtain ⟨γ,rfl⟩ := e.permCongr.surjective σ
      exact (hf γ x).symm.trans (congrArg f (h ⟨γ,(ho _).mpr hs⟩))
    · intro h σ
      exact f.injective ((hf _ _).trans (h ⟨_,(ho _).mp σ.property⟩))
  let F : Schur.fixed ρ (young (u ∘ e)) ≃ₗ[K] Schur.fixed τ (young u) :=
    { toFun := fun x => ⟨f x.val,(hh x.val).mp x.property⟩
      invFun := fun y => ⟨f.symm y.val,(hh _).mpr (by rw [f.apply_symm_apply]; exact y.property)⟩
      left_inv := fun x => Subtype.ext (f.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (f.apply_symm_apply _)
      map_add' := fun x y => Subtype.ext (map_add f _ _)
      map_smul' := fun c x => Subtype.ext (map_smul f _ _) }
  exact congrArg Nat.cast F.finrank_eq

end

variable (ρ : Perm V →* Module.End K A)

omit [Fintype V] [Module.Finite K A] in
theorem rank_perm (u : V → Fin n) (g : Perm V) :
    Alternant.rank ρ (u ∘ g) = Alternant.rank ρ u := by
  let f : A ≃ₗ[K] A := LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
    (by rw [← Module.End.mul_eq_comp,← map_mul,mul_inv_cancel,map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp,← map_mul,inv_mul_cancel,map_one]; rfl)
  apply transport ρ ρ g (f := f) _ u
  intro σ x
  have he : g.permCongr σ * g = g * σ := by
    ext i
    simp
  change ρ g (ρ σ x) = ρ (g.permCongr σ) (ρ g x)
  rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul,he]

omit [Fintype V] [Module.Finite K A] in
theorem rank_relabel (u : V → Fin n) (g : Perm (Fin n)) :
    Alternant.rank ρ (g ∘ u) = Alternant.rank ρ u := by
  have h : young (g ∘ u) = young u := by
    ext σ
    exact ⟨fun h i => g.injective (h i),fun h i => congrArg g (h i)⟩
  rw [Alternant.rank,Alternant.rank,h]

omit [Fintype V] [Module.Finite K A] in
theorem rank_distinct (u : V → Fin n) (hu : Function.Injective u) :
    Alternant.rank ρ u = (finrank K A : ℤ) := by
  have h : Schur.fixed ρ (young u) = ⊤ := by
    apply top_unique
    intro x _ σ
    rw [show σ.val = 1 from Perm.ext fun i => hu (σ.property i),map_one]
    rfl
  rw [Alternant.rank,h,finrank_top]

end Types

end Collisions

end
end CommutingLifts
