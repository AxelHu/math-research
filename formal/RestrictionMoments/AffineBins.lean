import RestrictionMoments.Truncated

/-!
# The full affine estimate with nonconstant old Fourier layers
-/

namespace RestrictionMoments

noncomputable section
open Finset Module
open scoped Classical RealInnerProductSpace

variable {J E : Type*} [Fintype J]

variable [Fintype E] {x : E → Space J} {a w : E → ℝ} {A B : Finset ℝ}
    {v T M : ℝ} {q : ℕ}

def binConstant (D q : ℕ) (v : ℝ) :=
  (2 * (2 : ℝ)^v) * (2 * ((D : ℝ)^q + 1)^v)

/-- The diagonal part and the cost of genuine collisions are paid separately. -/
theorem Table.real_bound (p : Table A x a w T M) (hB : 0 < B.card)
    (hT : 0 < T) (hv : 0 < v) (hq : v ≤ (q : ℝ)) :
    (∑ u : J → B, realPowerSum (shifted x a (sample u)) w (v+1)) ≤
      (Fintype.card (J → B) : ℝ) * binConstant A.card q v *
        ((∑ i, w i ^ (v+1)) + T * (T / B.card)^v) := by
  let N := (Fintype.card (J → B) : ℝ)
  let C := 2 * ((A.card : ℝ)^q + 1)^v
  let K := 2 * (2 : ℝ)^v
  let r := (T / B.card)^v
  have hr : 0 ≤ r := by unfold r; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hK : 0 ≤ K := by unfold K; positivity
  apply (sum_le_sum (s := (univ : Finset (J → B)))
    (fun u _ => accumulate p.nonneg hv (shifted x a (sample u)))).trans
  rw [← mul_sum, sum_comm]
  simp_rw [← mul_sum]
  calc
    _ ≤ K * ∑ i, (N * C) * (w i ^ (v+1) + w i * r) := by
      apply mul_le_mul_of_nonneg_left _ hK
      refine sum_le_sum fun i _ => ?_
      apply (mul_le_mul_of_nonneg_left
        (p.truncated_moment hB hT i hv hq) (p.nonneg i)).trans
      rw [Real.rpow_add_of_nonneg (p.nonneg i) hv.le zero_le_one, Real.rpow_one]
      unfold N C r
      exact le_of_eq (by ring)
    _ ≤ K * ((N * C) * ((∑ i, w i ^ (v+1)) + T * r)) := by
      rw [← mul_sum, sum_add_distrib, ← sum_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right p.total hr))
        (mul_nonneg hN hC)) hK
    _ = _ := by unfold binConstant N C K r; ring

end
end RestrictionMoments
