module
public import CommutingLifts.FusionBasesEvaluation
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Obtaining a lift on every layer from one dimension comparison
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionBases

open Finset
open scoped Classical

namespace Layers

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : ℕ → Type*} [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)]


variable {F : ℕ → Submodule K V} {p : ∀ i, F (i+1) →ₗ[K] B i}

theorem step {i : ℕ} (inc : F i ≤ F (i+1))
    (exactness : ∀ v : F (i+1), p i v = 0 ↔ v.val ∈ F i) :
    finrank K (LinearMap.range (p i)) + finrank K (F i) = finrank K (F (i+1)) := by
  let j : F i →ₗ[K] F (i+1) := Submodule.inclusion inc
  have h : LinearMap.range j = LinearMap.ker (p i) := by
    ext v
    rw [LinearMap.mem_ker, exactness]
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro hv
      exact ⟨⟨v.val, hv⟩, Subtype.ext rfl⟩
  have hinj : Function.Injective j := Submodule.inclusion_injective inc
  rw [← LinearMap.finrank_range_of_inj hinj, h]
  exact (p i).finrank_range_add_finrank_ker

theorem telescope {n : ℕ} (bot : F 0 = ⊥)
    (inc : ∀ i < n, F i ≤ F (i+1))
    (exactness : ∀ i < n, ∀ v : F (i+1), p i v = 0 ↔ v.val ∈ F i) :
    ∑ i ∈ range n, finrank K (LinearMap.range (p i)) = finrank K (F n) := by
  induction n with
  | zero => rw [bot]; simp
  | succ n ih =>
    rw [sum_range_succ, ih (fun i h => inc i (by omega))
      (fun i h => exactness i (by omega)), add_comm]
    exact step (inc n (by omega)) (exactness n (by omega))

variable [∀ i, FiniteDimensional K (B i)]

theorem full {n : ℕ} (bot : F 0 = ⊥) (top : F n = ⊤)
    (inc : ∀ i < n, F i ≤ F (i+1))
    (exactness : ∀ i < n, ∀ v : F (i+1), p i v = 0 ↔ v.val ∈ F i)
    (lower : ∑ i ∈ range n, finrank K (B i) ≤ finrank K V)
    {i : ℕ} (hi : i < n) : Function.Surjective (p i) := by
  have ht := telescope bot inc exactness
  rw [top] at ht
  have lim (j : ℕ) (_ : j ∈ range n) :
      finrank K (LinearMap.range (p j)) ≤ finrank K (B j) :=
    (LinearMap.range (p j)).finrank_le
  have eq : ∑ j ∈ range n, finrank K (LinearMap.range (p j)) =
      ∑ j ∈ range n, finrank K (B j) := by
    refine le_antisymm (sum_le_sum lim) ?_
    rw [ht]
    simpa using lower
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  exact (sum_eq_sum_iff_of_le lim).mp eq i (mem_range.mpr hi)

end Layers

end FusionBases

end
end CommutingLifts
