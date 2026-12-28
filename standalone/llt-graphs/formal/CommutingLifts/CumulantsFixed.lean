module
public import CommutingLifts.CumulantsOnTop

/-!
# The trace map identifies the exact invariant subspace
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Schur
open Finset Module
open scoped Classical

variable {G K R W : Type*} [Group G] [Field K] [CharZero K]
    [AddCommGroup R] [Module K R] [AddCommGroup W] [Module K W]
    (ρ : G →* Module.End K R) (S : Subgroup G)

def fixed : Submodule K R where
  carrier := {v | ∀ σ : S, ρ σ.val v = v}
  zero_mem' σ := map_zero _
  add_mem' hv hw σ := by rw [map_add,hv σ,hw σ]
  smul_mem' a v hv σ := by rw [map_smul,hv σ]

variable [Fintype S] (u : W →ₗ[K] R) (p : R →ₗ[K] W)
    (h : ∀ x, p (u x) = (Fintype.card S : K) • x)
    (e : ∀ y, u (p y) = ∑ σ : S, ρ σ.val y)

omit [CharZero K] in
theorem averaged (y : R) : (∑ σ : S, ρ σ.val y) ∈ fixed ρ S := by
  intro τ
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ ?_
  intro σ
  change ρ τ.val (ρ σ.val y) = ρ (τ.val * σ.val) y
  rw [map_mul]
  rfl

include h e in
theorem fixed_rank :
    finrank K (fixed ρ S) = finrank K W := by
  let a : K := Fintype.card S
  have hn : a ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hinj : Function.Injective u := by
    intro x y he
    have he' := congrArg p he
    rw [h,h] at he'
    exact smul_right_injective _ hn he'
  have hr : LinearMap.range u = fixed ρ S := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      have he := averaged ρ S (u x)
      rw [← e,h,map_smul] at he
      have hk := (fixed ρ S).smul_mem a⁻¹ he
      rwa [inv_smul_smul₀ hn] at hk
    · intro v hv
      have hv' : ∀ σ : S, ρ σ.val v = v := hv
      refine ⟨a⁻¹ • p v,?_⟩
      rw [map_smul,e]
      simp_rw [hv']
      rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul K,inv_smul_smul₀ hn]
  rw [← hr]
  exact (LinearEquiv.ofInjective u hinj).finrank_eq.symm

end Schur

end Cumulants

end
end CommutingLifts
