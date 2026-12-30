module
public import CommutingLifts.MinorSpan
public import CommutingLifts.CommutingTriple
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Three generators and the dimension of the unital algebra
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Matrix Polynomial

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {A Y Z : Matrix ι ι R}

theorem order_three (hY : Commute A Y) (hZ : Commute A Z) (h : Commute Y Z)
    {U : Matrix ι ι R} (hu : U ∈ Submonoid.closure ({A,Y,Z} : Set (Matrix ι ι R))) :
    ∃ a b c : ℕ, U = A ^ a * (Y ^ b * Z ^ c) := by
  induction hu using Submonoid.closure_induction_left with
  | one => exact ⟨0,0,0,by simp⟩
  | mul_left X hx _ _ ih =>
    obtain ⟨a,b,c,rfl⟩ := ih
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨a+1, b, c, by rw [pow_succ', Matrix.mul_assoc]⟩
    · exact ⟨a, b+1, c, by rw [(hY.symm.pow_right a).left_comm, pow_succ', Matrix.mul_assoc X]⟩
    · exact ⟨a, b, c+1, by rw [(hZ.symm.pow_right a).left_comm,
        (h.symm.pow_right b).left_comm, pow_succ']⟩

/-- The determinantal bound for arbitrary members of the generated algebra
and arbitrary linear observables of matrices. -/
theorem algebra_minors (hY : Commute A Y) (hZ : Commute A Z) (h : Commute Y Z)
    {m : ℕ} (hm : Fintype.card ι < m)
    (V : Fin m → Matrix ι ι R) (hv : ∀ j, V j ∈ Algebra.adjoin R ({A,Y,Z} : Set (Matrix ι ι R)))
    (f : Fin m → (Matrix ι ι R →ₗ[R] R)) :
    (Matrix.of fun i j => f i (V j)).det = 0 := by
  have hs (j : Fin m) : V j ∈ Submodule.span R
      (Submonoid.closure ({A,Y,Z} : Set (Matrix ι ι R)) : Set (Matrix ι ι R)) := by
    rw [← Algebra.adjoin_eq_span]
    exact hv j
  rw [← Ideal.mem_bot]
  apply extend_cols (LinearMap.pi f) _ V hs
  intro W hw
  apply dual_rows W _ f
  intro u v
  choose a b c hh using fun j => order_three hY hZ h (hw j)
  rw [funext hh, Ideal.mem_bot]
  exact triple hY hZ h hm u v a b c

/-- The dimension bound for the unital algebra over any field. -/
theorem dimension {K : Type*} [Field K] {X B C : Matrix ι ι K}
    (hB : Commute X B) (hC : Commute X C) (h : Commute B C) :
    Module.finrank K (Algebra.adjoin K ({X,B,C} : Set (Matrix ι ι K))) ≤ Fintype.card ι := by
  let S := (Algebra.adjoin K ({X,B,C} : Set (Matrix ι ι K))).toSubmodule
  let m := Module.finrank K S
  let e := Module.finBasis K S
  choose f hf using fun i : Fin m => (e.coord i).exists_extend
  let V : Fin m → Matrix ι ι K := fun i => S.subtype (e i)
  have hv (j : Fin m) : V j ∈ Algebra.adjoin K ({X,B,C} : Set (Matrix ι ι K)) := (e j).property
  have hi : Matrix.of (fun i j => f i (V j)) = (1 : Matrix (Fin m) (Fin m) K) := by
    ext i j
    change (f i ∘ₗ S.subtype) (e j) = _
    rw [hf i, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
  by_contra! hm
  have ht := algebra_minors hB hC h (m := m) hm V hv f
  rw [hi, Matrix.det_one] at ht
  exact one_ne_zero ht

end Plane

end
end CommutingLifts
