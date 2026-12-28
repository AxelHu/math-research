module
public import CommutingLifts.CollisionsLevels

/-!
# Interpolation on the allowed word rows in each cumulative degree
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Matrix Cumulants
open scoped Classical

namespace Filtered
variable {K I U : Type*} [Field K] [Fintype I] [LinearOrder I]
    (P : Matrix U I K) (d : I → ℕ) (r : I → U)

abbrev Below (d : I → ℕ) (n : ℕ) := {i // d i ≤ n}

theorem uniqueness (ht : ∀ i j, i < j → P (r i) j = 0)
    (hd : ∀ i, P (r i) i ≠ 0) (n : ℕ) {v : U → K} (hv : v ∈ low P d n)
    (hz : ∀ i, d i ≤ n → v (r i) = 0) : v = 0 := by
  obtain ⟨x,hx,rfl⟩ := hv
  have he (i : I) : x i = 0 := by
    induction i using (wellFounded_lt (α := I)).induction with
    | h i ih =>
      by_cases hi : d i ≤ n
      · have h := hz i hi
        rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at h
        · exact (mul_eq_zero.mp h).resolve_left (hd i)
        · intro j _ hj
          rcases lt_or_gt_of_ne hj with hj|hj
          · rw [ih _ hj,mul_zero]
          · rw [ht _ _ hj,zero_mul]
      · exact hx i (lt_of_not_ge hi)
  rw [show x = 0 from funext he,Matrix.mulVec_zero]

omit [LinearOrder I] in
def sample (n : ℕ) : (low P d n) →ₗ[K] (Below d n → K) where
  toFun v i := v.val (r i.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem interpolation (ht : ∀ i j, i < j → P (r i) j = 0)
    (hd : ∀ i, P (r i) i ≠ 0) (hp : Function.Injective P.mulVec) (n : ℕ) :
    Function.Bijective (sample P d r n) := by
  have hi : Function.Injective (sample P d r n) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    apply Subtype.ext
    exact uniqueness P d r ht hd n v.property (fun i h => congrFun hv ⟨i,h⟩)
  refine ⟨hi,LinearMap.range_eq_top.mp ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj hi,low_rank _ _ hp,Module.finrank_pi]

theorem fit (ht : ∀ i j, i < j → P (r i) j = 0)
    (hd : ∀ i, P (r i) i ≠ 0) (hp : Function.Injective P.mulVec) (n : ℕ)
    (v : U → K) : ∃ z ∈ low P d n, ∀ i, d i ≤ n → v (r i) = z (r i) := by
  obtain ⟨z,hz⟩ := (interpolation P d r ht hd hp n).2 (fun i => v (r i.val))
  exact ⟨z.val,z.property,fun i h => congrFun hz.symm ⟨i,h⟩⟩

end Filtered

end Collisions

end
end CommutingLifts
