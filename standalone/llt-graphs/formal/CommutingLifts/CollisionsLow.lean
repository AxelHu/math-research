module
public import CommutingLifts.CollisionsRadial

/-!
# Truncating constant generators and inserting a difference variable
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions MvPolynomial Matrix
open scoped Classical
namespace Filtered

variable {K T I J U W : Type*} [CommRing K] [LinearOrder T]
    [Fintype I] (P : Matrix U I K) (d : I → ℕ)


/-- Truncation of a scalar frame. No independence is assumed. -/
def low (n : ℕ) : Submodule K (U → K) where
  carrier := {v | ∃ x, (∀ i, n < d i → x i = 0) ∧ P *ᵥ x = v}
  zero_mem' := ⟨0,fun _ _ => rfl,Matrix.mulVec_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,fun i h => by rw [Pi.add_apply,hx _ h,hy _ h,zero_add],mulVec_add _ _ _⟩
  smul_mem' := by
    rintro a v ⟨x,hx,rfl⟩
    exact ⟨a • x,fun i h => by rw [Pi.smul_apply,hx _ h,smul_zero],Matrix.mulVec_smul _ _ _⟩

theorem low_mono : Monotone (low P d) := by
  rintro n m h _ ⟨x,hx,rfl⟩
  exact ⟨x,fun i hi => hx i (lt_of_le_of_lt h hi),rfl⟩

theorem low_col (i : I) : P.col i ∈ low P d (d i) := by
  refine ⟨Pi.single i 1,?_,Matrix.mulVec_single_one P i⟩
  intro j hj
  exact Pi.single_eq_of_ne (fun h => hj.ne (congrArg d h.symm)) _

def atRoot (t : MvPolynomial T K) : Matrix U I (MvPolynomial T K) :=
  Matrix.of fun w i => t ^ d i * MvPolynomial.C (P w i)

def lift (t : MvPolynomial T K) (n : ℕ) (v : U → K) (w : U) :=
  t ^ n * MvPolynomial.C (v w)

omit [LinearOrder T] in
theorem extend (t : MvPolynomial T K) {n : ℕ} {v : U → K} (h : v ∈ low P d n) :
    lift t n v ∈ (atRoot P d t).mulVecLin.range := by
  obtain ⟨x,hx,rfl⟩ := h
  refine ⟨fun i => t ^ (n - d i) * MvPolynomial.C (x i),?_⟩
  funext w
  change (∑ i, t ^ d i * MvPolynomial.C (P w i) *
    (t ^ (n - d i) * MvPolynomial.C (x i))) = t ^ n * MvPolynomial.C (∑ i, P w i * x i)
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : d i ≤ n
  · rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le he,map_mul]
  · simp [hx i (lt_of_not_ge he)]

end Filtered

end Collisions

end
end CommutingLifts
