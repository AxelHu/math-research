import EntropySecondOrder.Gap

/-!
# The backward square completion

Only the velocity at the current time is used. A positive quadratic
penalty will allow a proof by a minimum on a compact cylinder, without
assuming a solution of a matrix ODE.
-/

noncomputable section
open scoped RealInnerProductSpace
open Real Filter Set

namespace EntropySecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Frame

variable (P : Frame E) {A dA : E →L[ℝ] E}

/-- The nonnegative remainder of the moving quadratic form. -/
theorem energy_cross (h : Contraction A) (z : E) :
    P.Q A + ⟪P.speed A z - P.D (P.e + z), A (P.e + z)⟫ +
      ⟪P.D (A (P.e + z)), A (P.e + z)⟫ ≥ 0 := by
  have hm : P.speed A z - P.D (P.e + z) = z - P.e - (2:ℝ) • A z := by
    rw [speed, map_add, P.first]
    abel
  rw [hm]
  have h₁ := P.base (A (P.e+z))
  have h₂ := h.square z
  have h₃ : ⟪z,A P.e⟫ = ⟪P.e,A z⟫ := by
    rw [← h.symm, real_inner_comm]
  have aux : 0 ≤ P.Q A + ⟪z-P.e-(2:ℝ) • A z,A (P.e+z)⟫ +
      ⟪A (P.e+z),A (P.e+z)⟫ := by
    simp only [Q, x, map_add, inner_sub_left, inner_add_right, inner_add_left,
      real_inner_smul_left, h₃, real_inner_comm (A P.e) (A z)]
    linarith only [h₂]
  exact aux.trans (add_le_add le_rfl h₁)

theorem energy (h : Contraction A) (hd : P.Riccati A dA) (z : E) :
    0 ≤ 2 * P.Q A + ⟪P.e+z,dA (P.e+z)⟫ +
      2 * ⟪P.speed A z,A (P.e+z)⟫ := by
  have hc := P.energy_cross h z
  rw [inner_sub_left] at hc
  linarith only [hc, hd (P.e+z)]

/-- The initial penalty can lose at most its reciprocal. -/
theorem floor_bound (h : Contraction A) (z : E) {w : ℝ} (hw : 0 < w) :
    P.x A - w⁻¹ ≤ ⟪P.e + z,A (P.e + z)⟫ + w * ⟪z,z⟫ := by
  have h₁ : -‖z‖ ≤ ⟪z,A P.e⟫ := by
    apply (abs_le.mp _).1
    have hk : ‖A P.e‖ ≤ 1 := (h.decreases P.e).trans_eq P.unit
    have hi := norm_inner_le_norm (𝕜 := ℝ) z (A P.e)
    rw [Real.norm_eq_abs] at hi
    exact hi.trans (mul_le_of_le_one_right (norm_nonneg _) hk)
  have h₂ := sq_nonneg (w*‖z‖-1)
  have h₃ : 0 ≤ w*‖z‖^2-2*‖z‖+w⁻¹ := by
    apply nonneg_of_mul_nonneg_left _ hw
    linarith only [h₂,inv_mul_cancel₀ hw.ne']
  unfold x
  rw [map_add, inner_add_left, inner_add_right, inner_add_right,
    ← h.symm P.e z, real_inner_comm z (A P.e), real_inner_self_eq_norm_sq]
  linarith only [h₁,h₃,h.nonneg z]

/-- Once the penalty solves the scalar equation, the derivative along
the affine tangent with velocity `speed` is nonnegative. -/
theorem penalty (h : Contraction A) (hd : P.Riccati A dA)
    {y : ℝ} (hy : P.Average A y) {w : ℝ} (hw : 0 < w) (z : E) :
    0 ≤ ⟪P.e+z,dA (P.e+z) + A (P.speed A z)⟫ + ⟪P.speed A z,A (P.e+z)⟫
       + ((-4 * (P.f A - P.loss A y)) * w * ⟪z,z⟫
         + w * (⟪z,P.speed A z⟫ + ⟪P.speed A z,z⟫)) + 2 * P.Q A := by
  rw [inner_add_right, ← h.symm _ (P.speed A z),
    real_inner_comm (P.speed A z) (A (P.e+z)), real_inner_comm (P.speed A z) z]
  linarith only [P.energy h hd z,
    mul_le_mul_of_nonneg_left (P.speed_bound h hy z) hw.le]

end Frame

end EntropySecondOrder
