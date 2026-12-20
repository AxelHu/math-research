import DependentRotations.WeakRealTrace

/-!
# The trace annihilator of the bracket plane centralizes nearby rotations
-/

noncomputable section
namespace DependentRotations.Mixing

variable {K E : Type*} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K}
  [H.Normal] {X Y : E →L[ℝ] E}

theorem commutes_tangent (hx : X ∈ tangentPlane ρ H)
    (htr : ∀ Z ∈ bracketPlane ρ H, opTrace (X*Z) = 0)
    (hy : Y ∈ tangentPlane ρ H) : X*Y = Y*X := by
  have hz := (bracketPlane_le_tangent (ρ := ρ) (H := H)) (bracket_mem_of_planes hx hy)
  apply sub_eq_zero.mp
  apply (tangentPlane_skew hz).eq_zero_of_trace (a := 1) (by simp)
  rw [mul_one,opTrace_bracket]
  exact htr _ (bracket_mem_of_planes hy hz)

theorem commutes_nearby (hx : X ∈ tangentPlane ρ H)
    (htr : ∀ Z ∈ bracketPlane ρ H, opTrace (X*Z) = 0) (a : K)
    (ha : ‖rotationOp ρ a - 1‖ < 1) : rotationOp ρ a * X = X * rotationOp ρ a := by
  let A := rotationOp ρ a
  let Z := A * X * rotationOp ρ a⁻¹ - X
  have hz : Z ∈ tangentPlane ρ H :=
    (tangentPlane ρ H).sub_mem (tangentPlane_conj hx a) hx
  have he : Z*A = A*X - X*A := by
    unfold Z A
    rw [sub_mul,mul_assoc _ (rotationOp ρ a⁻¹),← rotationOp_mul,inv_mul_cancel,rotationOp_one,
      mul_one]
  have ht : opTrace (Z*Z*A) = 0 := by
    rw [mul_assoc,opTrace_comm Z (Z*A),he,opTrace_bracket,commutes_tangent hx htr hz,
      sub_self,mul_zero,map_zero]
  have hzero : Z = 0 := (tangentPlane_skew hz).eq_zero_of_trace ha ht
  rw [hzero,zero_mul] at he
  exact sub_eq_zero.mp he.symm

end DependentRotations.Mixing
