module

public import CommutingLifts.RibbonFiltrationPolarization
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The image of the row-invariant tensors

In the tensor power indexed by the slots, use the ordinary action by
reindexing. The fixed subspace of all row permutations is spanned by
row repetitions provided that the order of the row group is invertible.
Taking a linear image then gives exactly the generated space used in
the tensor-square jet theorem. In particular, Q can be the product of
the column alternations on the full tensor power.
-/

@[expose] public section

namespace CommutingLifts.RibbonFiltration
noncomputable section

open Polynomial Finset
open scoped Classical



open TensorProduct
open scoped TensorProduct

variable {K W V : Type*} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V]


open PiTensorProduct

variable {I A : Type*} [Fintype I] (row : I → A)

local notation "Slots" => PiTensorProduct K (fun _ : I => W)
local notation "slotMap" => tprod K (s := fun _ : I => W)
local notation "act" => reindex K (fun _ : I => W)

/-- The symmetric tensors within each row, realized in the full tensor power. -/
def rowInvariants (K : Type*) [Field K] (W : Type*) [AddCommGroup W] [Module K W] :
    Submodule K (PiTensorProduct K (fun _ : I => W)) where
  carrier := {t | ∀ σ ∈ rowPerms row, reindex K (fun _ : I => W) σ t = t}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro x y hx hy σ hσ
    rw [map_add, hx σ hσ, hy σ hσ]
  smul_mem' := by
    intro a x hx σ hσ
    rw [map_smul, hx σ hσ]

private theorem inv_rowPerm {σ : Equiv.Perm I} (hσ : σ ∈ rowPerms row) :
    σ.symm ∈ rowPerms row := by
  apply (mem_rowPerms row).mpr
  intro i
  simpa only [Equiv.apply_symm_apply] using ((mem_rowPerms row).mp hσ (σ.symm i)).symm

theorem repeated_invariant (x : A → W) :
    repeated row slotMap x ∈ rowInvariants row K W := by
  intro σ hσ
  rw [repeated,reindex_tprod]
  congr 1
  ext i
  exact congrArg x ((mem_rowPerms row).mp (inv_rowPerm row hσ) i)

private theorem orbit_mem (t : Slots) :
    ∑ σ ∈ rowPerms row, act σ.symm t ∈ generated K (repeated row slotMap) := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r m =>
    simp only [map_smul,reindex_tprod,Equiv.symm_symm,← Finset.smul_sum]
    exact Submodule.smul_mem _ _ (row_sum_mem row slotMap m)
  | add x y hx hy =>
    simp only [map_add,Finset.sum_add_distrib]
    exact Submodule.add_mem _ hx hy

/-- The only step requiring that the characteristic not divide the row group order. -/
theorem generated_invariants (hc : ((rowPerms row).card : K) ≠ 0) :
    generated K (repeated row slotMap) = rowInvariants row K W := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact repeated_invariant row x
  · intro t ht
    have he : ∑ σ ∈ rowPerms row, act σ.symm t = ((rowPerms row).card : K) • t := by
      rw [Nat.cast_smul_eq_nsmul, ← Finset.sum_const]
      exact sum_congr rfl fun σ hσ => ht _ (inv_rowPerm row hσ)
    have h := orbit_mem row t
    rw [he] at h
    exact (Submodule.smul_mem_iff _ hc).mp h

variable (columnMap : PiTensorProduct K (fun _ : I => W) →ₗ[K] V)

/-- The codomain for the repeated-row jet calculation equals Q(R). -/
theorem generated_image (hc : ((rowPerms row).card : K) ≠ 0) :
    generated K (repeated row (columnMap.compMultilinearMap slotMap)) =
      (rowInvariants row K W).map columnMap := by
  rw [← generated_invariants row hc]
  unfold generated
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

theorem generated_image_charZero [CharZero K] :
    generated K (repeated row (columnMap.compMultilinearMap slotMap)) =
      (rowInvariants row K W).map columnMap := by
  apply generated_image row columnMap
  apply Nat.cast_ne_zero.mpr
  exact Finset.card_ne_zero.mpr ⟨Equiv.refl I,(mem_rowPerms row).mpr (fun _ => rfl)⟩

end
end CommutingLifts.RibbonFiltration
