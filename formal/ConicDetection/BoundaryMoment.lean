import ConicDetection.BoundaryCoordinates

/-!
# Exact moments of a split plane
-/

namespace ConicDetection

open Finset PhaseDetection PhaseDetection.Refinement

variable {I J K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [Fintype K] [Fintype V] [Fintype I]
variable {L : J → V →ₗ[K] K} {π τ : J → Equiv.Perm I}
variable {Q : QuadraticForm K V} {c : K} {ψ : AddChar K ℂ}

theorem split_sum (hψ : ψ.IsPrimitive) (hc : c ≠ 0) :
    (∑ u : K, ∑ t : K, ψ (c * u * t)) = (Fintype.card K : ℂ) := by
  classical
  rw [sum_eq_single (0 : K)]
  · simp
  · intro u _ hu
    simpa only [AddChar.mulShift_apply] using
      AddChar.sum_eq_zero_of_ne_one (hψ (mul_ne_zero hc hu))
  · simp

theorem split_moment (hψ : ψ.IsPrimitive)
    (e : (V × K × K) ≃ {z : Tables I V // Match L π τ z.1 z.2}) (hc : c ≠ 0)
    (hq : ∀ uv, defect Q (e uv).val.1 (e uv).val.2 = c * uv.2.1 * uv.2.2) :
    moment L Q π τ ψ 0 =
      Fintype.card V * (Fintype.card K : ℂ)^2 / (Fintype.card V : ℂ)^Fintype.card I ∧
    ∀ a : K, a ≠ 0 → moment L Q π τ ψ a / moment L Q π τ ψ 0 =
      (Fintype.card K : ℂ)⁻¹ := by
  classical
  have he (a : K) : moment L Q π τ ψ a =
      (Fintype.card V : ℂ) * (∑ u : K, ∑ t : K, ψ (a * c * u * t)) /
        (Fintype.card V : ℂ)^Fintype.card I := by
    unfold moment
    congr 1
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hq, ← mul_assoc]
    rw [sum_const,card_univ,nsmul_eq_mul]
  have h0 : moment L Q π τ ψ 0 =
      Fintype.card V * (Fintype.card K : ℂ)^2 / (Fintype.card V : ℂ)^Fintype.card I := by
    rw [he]
    simp [sq]
  refine ⟨h0,fun a ha => ?_⟩
  have hv : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hk : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [h0, he, split_sum hψ (mul_ne_zero ha hc), div_div_div_cancel_right₀ (pow_ne_zero _ hv),
    mul_div_mul_left _ _ hv, sq, ← div_div, div_self hk, one_div]

end ConicDetection
