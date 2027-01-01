import OrbitAvoidance

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Irreducible

variable {V I : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {T : I → V →ₗ[ℝ] V} (h : Strong T)
    {f : V →ₗ[ℝ] ℝ}

include h

omit [FiniteDimensional ℝ V] in
theorem Strong.direction (dim : 1 < Module.finrank ℝ V) (hf : f ≠ 0) :
    ∃ i, f.comp (T i) ≠ f ∧ f.comp (T i) ≠ -f := by
  by_contra hc
  have hm : ∀ i, f.comp (T i) = f ∨ f.comp (T i) = -f := by
    intro i
    by_cases e : f.comp (T i) = f
    · exact Or.inl e
    · exact Or.inr (Classical.byContradiction fun h' => hc ⟨i,e,h'⟩)
  have hk : Function.Injective f := by
    have hF : ∀ U ∈ ({f.ker} : Set (Submodule ℝ V)), U ≠ ⊤ := by
      intro U hU
      rw [show U = f.ker from hU]
      exact fun e => hf (LinearMap.ker_eq_top.mp e)
    have inv (i : I) : Set.MapsTo (T i) (covered {f.ker}) (covered {f.ker}) := by
      rintro x ⟨U,hU,hx⟩
      have e : U = f.ker := hU
      subst U
      refine ⟨f.ker,rfl,LinearMap.mem_ker.mpr ?_⟩
      change (f.comp (T i)) x = 0
      rcases hm i with h₁|h₂
      · rw [h₁]
        exact hx
      · rw [h₂, LinearMap.neg_apply, LinearMap.mem_ker.mp hx, neg_zero]
    intro x y he
    have hs : x-y ∈ f.ker := LinearMap.mem_ker.mpr (by rw [map_sub, he, sub_self])
    exact sub_eq_zero.mp (h _ (Set.finite_singleton _) hF inv (x-y) ⟨f.ker,rfl,hs⟩)
  have le := LinearMap.finrank_le_finrank_of_injective hk
  rw [Module.finrank_self] at le
  exact dim.not_ge le

/-- A nonzero invariant orbit cannot lie on two opposite affine hyperplanes. -/
theorem Strong.no_levels (dim : 1 < Module.finrank ℝ V) (hf : f ≠ 0)
    {X : Set V} (inv : ∀ i, Set.MapsTo (T i) X X) {v : V} (hv : v ∈ X) (hn : v ≠ 0)
    {c : ℝ} (level : ∀ x ∈ X, |f x| = c) : False := by
  obtain ⟨i,h₁,h₂⟩ := h.direction dim hf
  let A := f.comp (T i) - f
  let B := f.comp (T i) + f
  have proper : ∀ U ∈ ({A.ker,B.ker} : Set (Submodule ℝ V)), U ≠ ⊤ := by
    intro U hu
    rcases Set.mem_insert_iff.mp hu with rfl|hU
    · exact fun he => h₁ (sub_eq_zero.mp (LinearMap.ker_eq_top.mp he))
    · rw [show U = B.ker from hU]
      exact fun he => h₂ (eq_neg_of_add_eq_zero_left (LinearMap.ker_eq_top.mp he))
  apply h.escape inv hv hn ((Set.finite_singleton _).insert _) proper
  intro x hx
  have e := (level _ (inv i hx)).trans (level x hx).symm
  rcases abs_eq_abs.mp e with ha|hb
  · exact ⟨A.ker,Set.mem_insert _ _,LinearMap.mem_ker.mpr (sub_eq_zero.mpr ha)⟩
  · exact ⟨B.ker,Set.mem_insert_of_mem _ rfl, LinearMap.mem_ker.mpr
      (show f (T i x)+f x = 0 by rw [hb,neg_add_cancel])⟩

end Irreducible
end FlagRecovery.Barrier
