module
public import CommutingLifts.CollisionsLevels

/-!
# Lifting an evaluated product frame to a polynomial basis
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Matrix MvPolynomial Cumulants Finset
open scoped Classical

namespace Homogeneous
variable {K T I U : Type*} [Field K] [Fintype I] [DecidableEq I]
    (d : I → ℕ) (M : Matrix I I (MvPolynomial T K))

/-- A square map of degree zero with equal generator shifts has constant
determinant, including a noninvertible map. -/
theorem det_constant (h : ∀ i j, Degree.slice (d i) (d j) (M i j) = M i j)
    (u : T → K) : MvPolynomial.C (eval u M.det) = M.det := by
  rw [Matrix.det_apply',map_sum,map_sum]
  apply sum_congr rfl
  intro σ _
  rw [map_mul,map_mul,map_intCast,map_intCast]
  congr 1
  by_cases hs : ∀ i, d (σ i) ≤ d i
  · have he := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => hs i)).mp (Equiv.sum_comp σ d)
    rw [map_prod,map_prod]
    apply prod_congr rfl
    intro i hi
    have hf := h (σ i) i
    rw [he i hi,Degree.slice,ite_eq_left le_rfl,Nat.sub_self] at hf
    have hz : (M (σ i) i).IsHomogeneous 0 := by
      rw [← hf]
      exact homogeneousComponent_isHomogeneous _ _
    rw [Bridge.constant hz,eval_C]
  · obtain ⟨i,hi⟩ := not_forall.mp hs
    have hf := h (σ i) i
    rw [Degree.slice,ite_eq_right hi,LinearMap.zero_apply] at hf
    rw [Finset.prod_eq_zero (f := fun j => M (σ j) j) (mem_univ i) hf.symm,map_zero,map_zero]

theorem unit (h : ∀ i j, Degree.slice (d i) (d j) (M i j) = M i j)
    (u : T → K) (hu : Function.Injective (M.map (eval u)).mulVec) : IsUnit M.det := by
  have hh := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hu)
  have he : IsUnit (eval u M.det) := by
    rw [RingHom.map_det]
    exact hh
  rw [← det_constant d M h u]
  exact he.map _

theorem same_frame (P Q : Matrix U I (MvPolynomial T K))
    (hp : Function.Injective P.mulVec) (h : ∀ i, Q.col i ∈ P.mulVecLin.range)
    (hP : Degree.Graded 0 d P) (hQ : Degree.Graded 0 d Q) (u : T → K)
    (hu : Function.Injective (Q.map (eval u)).mulVec) :
    Q.mulVecLin.range = P.mulVecLin.range := by
  obtain ⟨N,hN⟩ := Bridge.factor_matrix P Q h
  subst Q
  have he (i j : I) : Degree.slice (d i) (d j) (N i j) = N i j :=
    Degree.coordinates hP hp (n := d j) (x := N.col j) (fun k => hQ k j) i
  refine Bridge.equal_range P N (unit d N he u ?_)
  intro x y hxy
  apply hu
  rw [Matrix.map_mul,← mulVec_mulVec,← mulVec_mulVec,hxy]

end Homogeneous

end Collisions

end
end CommutingLifts
