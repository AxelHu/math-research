module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Truncated images of linear maps on a fiber with weighted coordinates
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

variable {K I J : Type*} [Field K]

/-- Weight strictly below the cutoff, including the empty space at zero. -/
def window (K : Type*) [Field K] (d : I → ℕ) (k : ℕ) : Submodule K (I → K) where
  carrier := {v | ∀ i, k ≤ d i → v i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro u v h g i e
    simp [h i e, g i e]
  smul_mem' := by
    intro a v h i e
    simp [h i e]

variable (d : I → ℕ)

theorem window_zero : window K d 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro v h
  change v = 0
  exact funext fun i => h i (Nat.zero_le _)

theorem window_all {k : ℕ} (h : ∀ i, d i < k) : window K d k = ⊤ := by
  apply eq_top_iff.mpr
  exact fun _ _ i hi => absurd hi (not_le.mpr (h i))

def windowEquiv (K : Type*) [Field K] (k : ℕ) :
    window K d k ≃ₗ[K] ({i // d i < k} → K) where
  toFun v i := v.val i
  invFun v := ⟨fun i => if h : d i < k then v ⟨i,h⟩ else 0,
    fun _ hi => dite_eq_right (not_lt.mpr hi)⟩
  left_inv := by
    intro v
    apply Subtype.ext
    funext i
    dsimp
    split
    · rfl
    · exact (v.property i (by omega)).symm
  right_inv := by
    intro v
    funext i
    exact dite_eq_left i.property
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

variable [Fintype I]
def count (k : ℕ) := #{i | d i < k}

theorem window_rank (K : Type*) [Field K] (k : ℕ) :
    finrank K (window K d k) = count d k := by
  rw [(windowEquiv d K k).finrank_eq, finrank_pi, Fintype.card_subtype]
  rfl

theorem count_succ (k : ℕ) : count d (k+1) = count d k + #{i | d i = k} := by
  have h := card_filter_add_card_filter_not (s := univ.filter (fun i => d i < k+1))
    (fun i => d i < k)
  rw [filter_filter, filter_filter] at h
  simpa only [count, show (fun i => d i < k+1 ∧ d i < k) = (fun i => d i < k) from
    funext fun i => propext (by omega),
    show (fun i => d i < k+1 ∧ ¬ d i < k) = (fun i => d i = k) from
    funext fun i => propext (by omega)] using h.symm

theorem rank_restriction [AddCommGroup J] [Module K J] (f : (I → K) →ₗ[K] J) (S : Submodule K (I → K)) :
    finrank K (S.map f) + finrank K (S ⊓ LinearMap.ker f : Submodule K (I → K)) =
      finrank K S := by
  have h := (f.comp S.subtype).finrank_range_add_finrank_ker
  rw [← Submodule.finrank_map_subtype_eq S (LinearMap.ker (f.comp S.subtype))] at h
  have e : LinearMap.range (f.comp S.subtype) = S.map f := by
    rw [LinearMap.range_comp,Submodule.range_subtype]
  have g : (LinearMap.ker (f.comp S.subtype)).map S.subtype = S ⊓ LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.property,hv⟩
    · exact fun m => ⟨⟨x,m.1⟩,m.2,rfl⟩
  rwa [e,g] at h

end ModularDefect

end
end CommutingLifts
