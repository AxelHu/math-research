import HighDegree.ThreeValues

/-!
# The three split fibers and the critical locus in any field of characteristic 29
-/

namespace HighDegree.ThreeValues

open HighDegree.Coefficients Polynomial

variable (K : Type*) [Field K] [CharP K 29]

theorem split_fibers :
    poly K poles = (([0,1,3,4,6,11,12,13,15] : Coeffs).map (fun t : ℕ => X - C (t : K))).prod ∧
    poly K zeros = (([5,8,9,14,16,20,21,23,25,27] : Coeffs).map
      (fun t : ℕ => X - C (t : K))).prod ∧
    poly K other = (([2,7,10,17,18,19,22,24,26,28] : Coeffs).map
      (fun t : ℕ => X - C (t : K))).prod ∧
    poly K zeros = poly K other + C 5 * poly K poles := by
  have hp : 0 < 29 := by decide
  refine ⟨(congruent K hp fibers.1).symm.trans (product_poly (K := K) (p := 29)
      [0,1,3,4,6,11,12,13,15] (by decide)),
    (congruent K hp fibers.2.1).symm.trans (product_poly (K := K) (p := 29)
      [5,8,9,14,16,20,21,23,25,27] (by decide)),
    (congruent K hp fibers.2.2.1).symm.trans (product_poly (K := K) (p := 29)
      [2,7,10,17,18,19,22,24,26,28] (by decide)), ?_⟩
  rw [congruent K hp fibers.2.2.2, poly_plus, poly_scale]
  norm_num

theorem jacobian :
    poly K jac = derivative (poly K zeros) * poly K poles -
      poly K zeros * derivative (poly K poles) := by
  have h := congruent K (by decide : 0 < 29) critical.1
  rw [poly_times,poly_plus,poly_times,poly_deriv,poly_deriv] at h
  rw [h,add_sub_cancel_right]

variable {K}

theorem simple {x : K} (hx : (poly K jac).eval x = 0) :
    (poly K poles).eval x ≠ 0 ∧ (derivative (poly K jac)).eval x ≠ 0 := by
  have hp : 0 < 29 := by decide
  constructor
  · intro h
    have he := congrArg (Polynomial.eval x) (congruent K hp critical.2.1)
    rw [poly_times,poly_plus,poly_times] at he
    simp [poly,hx,h] at he
  · intro h
    have he := congrArg (Polynomial.eval x) (congruent K hp critical.2.2)
    rw [poly_times,poly_plus,poly_times,poly_deriv] at he
    simp [poly,hx,h] at he

noncomputable def value (x : K) : K :=
  (poly K zeros).eval x / (poly K poles).eval x

theorem inverse {x : K} (hx : (poly K jac).eval x = 0) :
    (poly K recover).eval (value x) = x :=
  recover_point (by decide : 0 < 29) poles zeros recover jac mulRec recover_identity x hx
    (simple hx).1

theorem distinct {x y : K} (hx : (poly K jac).eval x = 0) (hy : (poly K jac).eval y = 0)
    (h : value x = value y) : x = y := by
  exact (inverse hx).symm.trans ((congrArg (Polynomial.eval · (poly K recover)) h).trans
    (inverse hy))

end HighDegree.ThreeValues
