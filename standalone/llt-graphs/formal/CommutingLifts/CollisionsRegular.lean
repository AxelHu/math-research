module
public import CommutingLifts.CollisionsMultiplicity
public import CommutingLifts.CollisionsLevels
public import CommutingLifts.CumulantsYoung

/-!
# The symmetric group action on scalar degree filtrations
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical
namespace Regular

variable {K V W T C L : Type*} [Field K] [LinearOrder V] [LinearOrder W]
    [Fintype V] [Fintype W]


abbrev Std (V : Type*) := (standard V).Word

def representation (V K : Type*) [LinearOrder V] [Fintype V] [Field K] :
    Perm V →* Module.End K (Std V → K) where
  toFun σ := (action K σ).mulVecLin
  map_one' := by
    apply LinearMap.ext
    intro x
    rw [act_id,mulVecLin_apply,Matrix.one_mulVec]
    rfl
  map_mul' σ τ := by
    apply LinearMap.ext
    intro x
    rw [act_mul_matrix,Matrix.mulVecLin_apply,← mulVec_mulVec]
    rfl

def Invariant (S : Submodule K (Std V → K)) := ∀ σ : Perm V, Carries (action K σ) S S

def act {S : Submodule K (Std V → K)} (h : Invariant S) : Perm V →* Module.End K S :=
  Virtual.restrict (representation V K) S (fun σ _ hx => h σ hx)

theorem inclusion {S : Submodule K (Std V → K)} (h : Invariant S) :
    S.subtype ∈ Virtual.hom (act h) (representation V K) := fun _ _ => rfl

theorem translate (σ τ : Perm V) (x : Std V → K) :
    representation V K σ x (std V τ) = x (std V (σ⁻¹ * τ)) := by
  change ((action K σ) *ᵥ x) (std V τ) = _
  rw [mulVec,dotProduct,Finset.sum_eq_single_of_mem (std V (σ⁻¹ * τ)) (mem_univ _)]
  · simp [action,left_std]
  · intro w _ hw
    obtain ⟨π,rfl⟩ := (std V).surjective w
    have he : τ ≠ σ * π := by
      intro e
      apply hw
      rw [e,inv_mul_cancel_left]
    simp [action,left_std,he]

theorem subaction {S T : Submodule K (Std V → K)} (hs : Invariant S) (ht : Invariant T)
    (h : S ≤ T) : Submodule.inclusion h ∈ Virtual.hom (act hs) (act ht) := fun _ _ => rfl

variable [LinearOrder T] [LinearOrder C] [Fintype T] [Fintype C]
    {g : Grid V C T} {s : ℕ} (D : g.Setting s) (hc : Function.Injective D.c)
    (π : Part s) (u : T → K) (n : ℕ)

abbrev piece := Bridge.levels D (standard V) u π n

include hc in
theorem stable : Invariant (piece D π u n) :=
  fun σ => Bridge.natural_levels D hc (act_nat K σ) π u n

abbrev fiber := act (stable D hc π u n)

end Regular

end Collisions

end
end CommutingLifts
