module

public import PhaseRigidity.Ray

@[expose] public section

/-!
# The two halves of a doubled unitary transformation

Each half separately has columns of squared norm one. A support
permutation can be selected from either half by the determinant formula.
-/

noncomputable section

namespace PhaseRigidity

open PhaseDetection.Tensor Matrix
open scoped ComplexConjugate Classical

variable {K D X : Type*} [Fintype D]

theorem support_permutation {P : Type*} {U : Matrices P D} (hu : Unitary U) (j : P) :
    ∃ e : D ≃ D, ∀ a, U j (e a) a ≠ 0 := by
  classical
  let M : Matrix D D ℂ := Matrix.of (U j)
  have h : Mᴴ * M = 1 := by
    ext a b
    rw [Matrix.mul_apply,Matrix.one_apply]
    simpa only [Matrix.conjTranspose_apply,M,Matrix.of_apply,Complex.star_def,mul_comm]
      using hu j b a
  have hd := Matrix.det_ne_zero_of_left_inverse h
  rw [Matrix.det_apply'] at hd
  obtain ⟨e,_,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  exact ⟨e,fun a => (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul he)) a
    (Finset.mem_univ a)⟩

theorem unit_column {P : Type*} {U : Matrices P D} (hu : Unitary U) (j : P) (a : D) :
    ∑ b, Complex.normSq (U j b a) = 1 := by
  have h := congrArg Complex.re (hu j a a)
  simpa only [Complex.mul_conj,Complex.re_sum,Complex.ofReal_re,ite_true,Complex.one_re] using h

variable [Fintype K] (R : K → X → D)

def half (U : Matrices (K × Bool) D) (s : Bool) (x : X) (b : K → D) : ℂ :=
  ∏ j, U (j,s) (b j) (R j x)

theorem half_norm [DecidableEq K] {U : Matrices (K × Bool) D} (hu : Unitary U)
    (s : Bool) (x : X) : ∑ b, Complex.normSq (half R U s x b) = 1 := by
  have h := Fintype.prod_sum (fun (j : K) (a : D) => Complex.normSq (U (j,s) a (R j x)))
  simpa only [half,map_prod,unit_column hu,Finset.prod_const_one] using h.symm

def word (x : X) (j : K) := R j x

def duplicate (b : K → D) (j : K × Bool) := b j.1

variable [Fintype X]

omit [Fintype D] in
theorem expand_pair (U : Matrices (K × Bool) D) (f : X → ℂ) (b : K → D) :
    expand (repeatRead R) f U (duplicate b) =
      ∑ x, f x * half R U true x b * half R U false x b := by
  simp only [expand,Fintype.prod_prod_type,Fintype.prod_bool,Finset.prod_mul_distrib,
    repeatRead,duplicate,half,mul_assoc]

omit [Fintype D] in
theorem expand_identity (g : X → ℂ) (b : K → D) :
    expand (repeatRead R) g identity (duplicate b) =
      ∑ x, if b = word R x then g x else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro x _
  by_cases he : b = word R x
  · subst b
    simp [identity,duplicate,word,repeatRead]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp he
  have hz : ∏ k, identity k (duplicate b k) (repeatRead R k x) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (j,true)) (by
      simp only [identity, duplicate, repeatRead]
      exact ite_eq_right (show b j ≠ R j x from hj))
  rw [hz,mul_zero,ite_eq_right he]

end PhaseRigidity
