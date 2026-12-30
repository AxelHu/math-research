module
public import CommutingLifts.CollisionsBooleanRank

/-!
# The inclusion layers in the actual permutation coordinates
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Equiv Finset Module
open scoped Classical

namespace Boolean
variable {U K : Type*} [LinearOrder U] [Field K] {b r k n : ℕ}

open Regular
variable [Fintype U] (B : Finset U)


/-- B is the set of positions in the shorter row. -/
def allocated (w : Std U) : Finset U := B.map ((std U).symm w).toEmbedding

section
omit [Fintype U]

omit [LinearOrder U] in
theorem allocated_card (w : Std U) : (allocated B w).card = B.card := card_map _

omit [LinearOrder U] in
theorem allocated_std (σ : Perm U) : allocated B (std U σ) = B.map σ.toEmbedding := by
  rw [allocated,Equiv.symm_apply_apply]

omit [LinearOrder U] in
theorem allocated_mem (w : Std U) (t : U) :
    t ∈ allocated B w ↔ ((std U).symm w)⁻¹ t ∈ B := by
  obtain ⟨σ,rfl⟩ := (std U).surjective w
  rw [allocated_std,Equiv.symm_apply_apply,mem_map]
  exact ⟨fun ⟨x,h,e⟩ => (show σ x = t from e) ▸ (by simpa using h),
    fun h => ⟨_,h,σ.apply_symm_apply _⟩⟩

def incidence (K : Type*) [Field K] (D : Finset U) : Std U → K :=
  fun w => if D ⊆ allocated B w then 1 else 0

theorem point (K : Type*) [Field K] {D : Finset U} (hD : D.card = B.card) (w : Std U) :
    incidence B K D w = if D = allocated B w then 1 else 0 := by
  simp only [incidence,show (D ⊆ allocated B w) ↔ D = allocated B w from
    ⟨fun h => eq_of_subset_of_card_le h ((allocated_card B w).trans_le hD.ge),fun e => e.le⟩]

def layer (K : Type*) [Field K] (r : ℕ) : Submodule K (Std U → K) :=
  Submodule.span K {x | ∃ D : Finset U, D.card = r ∧ x = incidence B K D}

theorem generator (K : Type*) [Field K] {D : Finset U} (hd : D.card = r) :
    incidence B K D ∈ layer B K r := Submodule.subset_span ⟨D,hd,rfl⟩

end

theorem extends_to [CharZero K] (D : Finset U) (h : D.card ≤ r) (hr : r ≤ B.card) :
    incidence B K D ∈ layer B K r := by
  have he : (((B.card - D.card).choose (r-D.card) : K)) • incidence B K D =
      ∑ E ∈ univ.powersetCard r with D ⊆ E, incidence B K E := by
    funext w
    rw [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,incidence]
    have hh := larger D (allocated B w) h (1 : K)
    rw [allocated_card,mul_one,← sum_filter] at hh
    simp only [incidence]
    rw [← sum_filter]
    rw [show ((univ.powersetCard r).filter (D ⊆ ·)).filter (· ⊆ allocated B w) =
        ((allocated B w).powersetCard r).filter (D ⊆ ·) by
      ext E
      simp only [mem_filter,mem_powersetCard,subset_univ,true_and]
      tauto,hh]
    split <;> simp
  have hn : (((B.card-D.card).choose (r-D.card)) : K) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.sub_le_sub_right hr D.card)).ne'
  apply (Submodule.smul_mem_iff _ hn).mp
  rw [he]
  exact Submodule.sum_mem _ fun E hE =>
    generator B K (mem_powersetCard.mp (mem_filter.mp hE).1).2

end Boolean

end Collisions

end
end CommutingLifts
