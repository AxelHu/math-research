module
public import CommutingLifts.CollisionsSites

/-!
# Extending constant subspaces without leaving the word coordinates
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Matrix MvPolynomial
open scoped Classical

namespace Filtered
variable {U I K T : Type*} [CommRing K] [Fintype I]
    (P : Matrix U I K) (x : U → MvPolynomial T K)

/-- A constant subspace, extended coefficient by coefficient. -/
def rowCoeff (x : U → MvPolynomial T K) (m : T →₀ ℕ) (w : U) := (x w).coeff m

theorem coeff_map [Fintype U] {W : Type*} (P : Matrix W U K) (m : T →₀ ℕ) :
    rowCoeff (P.map MvPolynomial.C *ᵥ x) m = P *ᵥ rowCoeff x m := by
  funext w
  simp only [rowCoeff,mulVec,dotProduct,Matrix.map_apply,coeff_sum,coeff_C_mul]

theorem constant_image [Fintype U] :
    x ∈ (P.map MvPolynomial.C).mulVecLin.range ↔
      ∀ m, rowCoeff x m ∈ P.mulVecLin.range := by
  constructor
  · rintro ⟨y,rfl⟩ m
    exact ⟨_,(coeff_map y P m).symm⟩
  · intro h
    let S := Finset.univ.biUnion fun w => (x w).support
    have he : x = ∑ m ∈ S, monomial m (1 : K) • (MvPolynomial.C ∘ rowCoeff x m) := by
      funext w
      have hs : (x w).support ⊆ S :=
        fun _ hp => Finset.mem_biUnion.mpr ⟨w,Finset.mem_univ _,hp⟩
      rw [Finset.sum_apply]
      refine (as_sum _).trans ((Finset.sum_subset hs ?_).trans ?_)
      · intro m _ hm
        rw [notMem_support_iff.mp hm,map_zero]
      · apply Finset.sum_congr rfl
        intro m _
        simp only [rowCoeff,Pi.smul_apply,smul_eq_mul,Function.comp_apply,mul_comm _ (C _),
          C_mul_monomial,mul_one]
    rw [he]
    apply Submodule.sum_mem
    intro m _
    apply Submodule.smul_mem
    obtain ⟨y,hy⟩ := h m
    refine ⟨MvPolynomial.C ∘ y,?_⟩
    rw [← hy]
    exact funext fun w => (RingHom.map_mulVec MvPolynomial.C P y w).symm

end Filtered

end Collisions

end
end CommutingLifts
