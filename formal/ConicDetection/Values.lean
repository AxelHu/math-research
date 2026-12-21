import ConicDetection.Conic

/-!
# Exact size of an effective test at maximum length
-/

namespace ConicDetection

open PhaseDetection

variable {F J I : Type*} [Field F] [Fintype F] [Fintype J] [Fintype I]
variable {p : J → Option F} {π τ : J → Equiv.Perm I} {ψ : AddChar F ℂ}

omit [Fintype J] in
/-- Normalize the two values of any line test on binary quadratics. -/
theorem conic_values_of_line (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    {c : F} (hc : c ≠ 0) (eq : ∀ a, moment (read p) (phase F) π τ ψ a =
      Fintype.card (Quad F) * quadraticSum ψ (a * c) /
        (Fintype.card (Quad F) : ℂ)^Fintype.card I) :
    moment (read p) (phase F) π τ ψ 0 =
      (Fintype.card F : ℂ)^4 / (Fintype.card F : ℂ)^(3 * Fintype.card I) ∧
    ∀ a : F, a ≠ 0 →
      ‖moment (read p) (phase F) π τ ψ a / moment (read p) (phase F) π τ ψ 0‖ ^ 2 =
        (Fintype.card F : ℝ)⁻¹ := by
  classical
  have hv : (Fintype.card (Quad F) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnz : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · rw [eq, zero_mul, quadraticSum_zero]
    have hcard : (Fintype.card (Quad F) : ℂ) = (Fintype.card F : ℂ)^3 := by
      simp [Quad, Fintype.card_prod]
      ring
    rw [hcard, ← pow_mul, ← pow_succ]
  · intro a ha
    rw [eq, eq, zero_mul, quadraticSum_zero, div_div_div_cancel_right₀ (pow_ne_zero _ hv),
      mul_div_mul_left _ _ hv, norm_div, div_pow,
      norm_quadraticSum_sq hF hψ (mul_ne_zero ha hc), Complex.norm_natCast]
    rw [sq, ← div_div, div_self hnz, one_div]

/-- Exact unphased value and squared modulus of the ratio. The statement
keeps both independent permutations, without first choosing representatives. -/
theorem conic_values (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    (hp : Function.Injective p) (hm : 3 ≤ Fintype.card I)
    (hn : Fintype.card J = Fintype.card I * 2) (h : Effective p π τ ψ) :
    moment (read p) (phase F) π τ ψ 0 =
      (Fintype.card F : ℂ)^4 / (Fintype.card F : ℂ)^(3 * Fintype.card I) ∧
    ∀ a : F, a ≠ 0 →
      ‖moment (read p) (phase F) π τ ψ a / moment (read p) (phase F) π τ ψ 0‖ ^ 2 =
        (Fintype.card F : ℝ)⁻¹ := by
  classical
  obtain ⟨c,hc,eq⟩ := saturated_moment (conic_agreement hp) (by decide) hm hn h
  exact conic_values_of_line hF hψ hc eq

end ConicDetection
