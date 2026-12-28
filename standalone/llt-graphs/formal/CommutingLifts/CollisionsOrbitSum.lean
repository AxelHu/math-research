module
public import CommutingLifts.CollisionsPull

/-!
# A regular-orbit test valid for every alphabet and content
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

namespace Regular
open Split

variable {K V W T C L : Type*} [Field K] [LinearOrder V] [LinearOrder W]
    [Fintype V] [Fintype W] [LinearOrder L] [Fintype L]


omit [LinearOrder V] [Fintype V] [LinearOrder L] [Fintype L] in
theorem read_bijective (σ : Std V) : Function.Bijective (fun w : V → L => view w σ) := by
  obtain ⟨τ,rfl⟩ := (std V).surjective σ
  refine Function.bijective_iff_has_inverse.mpr ⟨fun w => raw w ∘ τ.symm,?_,?_⟩
  · intro w
    funext i
    exact congrArg w (τ.apply_symm_apply i)
  · intro w
    apply Subtype.ext
    apply congrArg toLex
    exact funext (fun i => congrArg (raw w) (τ.symm_apply_apply i))

omit [LinearOrder L] in
theorem all_orbits (v : Word V L → K) :
    (∑ w : V → L, (pull K w)ᵀ *ᵥ (pull K w *ᵥ v)) =
      (Fintype.card (Std V) : K) • v := by
  funext x
  rw [Finset.sum_apply,Pi.smul_apply,Nat.cast_smul_eq_nsmul]
  have ht (w : V → L) (σ : Std V) : (pull K w *ᵥ v) σ = v (view w σ) :=
    along_apply _ _ _
  trans ∑ w : V → L, ∑ σ : Std V, if view w σ = x then v (view w σ) else 0
  · apply sum_congr rfl
    intro w _
    rw [mulVec,dotProduct]
    apply sum_congr rfl
    intro σ _
    rw [ht]
    simp [pull,along]
  rw [sum_comm]
  have he (σ : Std V) : (∑ w : V → L, if view w σ = x then v (view w σ) else 0) = v x := by
    let f : (V → L) ≃ Word V L := Equiv.ofBijective _ (read_bijective σ)
    refine (Equiv.sum_comp f (fun y => if y = x then v y else 0)).trans ?_
    simp
  simp only [he,sum_const,card_univ]

variable [LinearOrder T] [LinearOrder C] [Fintype T] [Fintype C]
    {g : Grid V C T} {s : ℕ} (D : g.Setting s) (hc : Function.Injective D.c)
    (π : Part s) (u : T → K) (n : ℕ)

include hc in
theorem all_iff [CharZero K] (v : Word V L → K) :
    v ∈ Split.atMost D π u L n ↔ ∀ w : V → L, pull K w *ᵥ v ∈ piece D π u n := by
  refine ⟨fun hv w => Bridge.natural_levels D hc (pull_nat K w) π u n hv,fun h => ?_⟩
  have ht : (∑ w : V → L, (pull K w)ᵀ *ᵥ (pull K w *ᵥ v)) ∈ Split.atMost D π u L n :=
    Submodule.sum_mem _ (fun w _ => Bridge.natural_levels D hc (push_nat K w) π u n (h w))
  have : Nonempty (Std V) := ⟨std V 1⟩
  rw [all_orbits] at ht
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')).mp ht

end Regular

end Collisions

end
end CommutingLifts
