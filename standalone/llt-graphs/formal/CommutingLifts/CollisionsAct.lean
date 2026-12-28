module
public import CommutingLifts.CollisionsCarries
public import CommutingLifts.CollisionsEvaluate

/-!
# Filtered actions for any constant matrix preserving a homogeneous image
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Matrix MvPolynomial Cumulants
open scoped Classical

namespace Carries
variable {R T I J U W : Type*} [CommRing R] [Fintype U] [Fintype I] [Fintype J]
    (P : Matrix W U R) (X : Matrix U I (MvPolynomial T R))
    (Y : Matrix W J (MvPolynomial T R)) (a : I → ℕ) (b : J → ℕ)

omit [Fintype I] in
theorem degree_map {M : Matrix J I (MvPolynomial T R)}
    (h : Y * M = P.map MvPolynomial.C * X)
    (hx : Degree.Graded 0 a X) (hy : Degree.Graded 0 b Y)
    (hinj : Function.Injective Y.mulVec) (j : J) (i : I) :
    Degree.slice (b j) (a i) (M j i) = M j i := by
  refine Degree.coordinates hy hinj (n := a i) (x := M.col i) ?_ j
  intro w
  change ((Y * M) w i).IsHomogeneous _
  rw [h,Matrix.mul_apply]
  apply IsHomogeneous.sum
  intro u _
  exact (hx u i).C_mul _

omit [Fintype I] in
theorem at_point {M : Matrix J I (MvPolynomial T R)}
    (h : Y * M = P.map MvPolynomial.C * X)
    (u : T → R) :
    Y.map (eval u) * M.map (eval u) = P * X.map (eval u) := by
  rw [← Matrix.map_mul,h,Matrix.map_mul]
  have he : (P.map (MvPolynomial.C (σ := T))).map (eval u) = P :=
    Matrix.ext fun _ _ => eval_C _
  rw [he]

theorem filtered (h : Carries (P.map MvPolynomial.C) X.mulVecLin.range Y.mulVecLin.range)
    (hx : Degree.Graded 0 a X) (hy : Degree.Graded 0 b Y)
    (hinj : Function.Injective Y.mulVec) (u : T → R) (n : ℕ) :
    Carries P (Filtered.low (X.map (eval u)) a n) (Filtered.low (Y.map (eval u)) b n) := by
  obtain ⟨M,hm⟩ := factor h
  apply (from_low _ _ _).mpr
  intro i hi
  refine ⟨(M.map (eval u)).col i,?_,?_⟩
  · intro j hj
    have ht := degree_map P X Y a b hm hx hy hinj j i
    rw [Degree.slice,ite_eq_right (not_le.mpr (lt_of_le_of_lt hi hj)),LinearMap.zero_apply] at ht
    exact (congrArg (eval u) ht.symm).trans (map_zero _)
  · exact funext fun w => congrFun (congrFun (at_point P X Y hm u) w) i

end Carries

end Collisions

end
end CommutingLifts
