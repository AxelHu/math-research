import PhaseDetection.GlueFibers
import PhaseDetection.Moments

/-!
# Moments of joined probes

The kernel may have dimension larger than the translation space. Its
cardinality is a common positive factor, so it has no effect on either
the complex comparison or the absolute-value comparison.
-/

namespace PhaseDetection.Glue

open Refinement Finset

variable {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable [Fintype I] [Fintype V] [Fintype F] {L : J → V →ₗ[F] F}
variable {a : QuadraticForm F V → F}

/-- All fibers have the cardinality of the kernel, even after repeated joins. -/
theorem Probe.moment_eq (P : Probe L I a) (Q : QuadraticForm F V)
    (ψ : AddChar F ℂ) (c : F) :
    moment L Q P.first P.second ψ c =
      Nat.card (LinearMap.ker P.parameter) * quadraticSum ψ (c * a Q) /
        (Fintype.card V : ℂ) ^ Fintype.card I := by
  classical
  obtain ⟨e, he⟩ := P.parametrization
  letI := Fintype.ofFinite (LinearMap.ker P.parameter)
  let e' : (LinearMap.ker P.parameter × F) ≃
      {z : Tables I V // Match L P.first P.second z.1 z.2} := e.toEquiv
  have hq (wt) : defect Q (e' wt).val.1 (e' wt).val.2 = a Q * wt.2^2 := (he wt).2 Q
  unfold moment
  congr 1
  rw [← e'.sum_comp, Fintype.sum_prod_type, Nat.card_eq_fintype_card]
  simp_rw [hq, ← mul_assoc]
  rw [sum_const, card_univ, nsmul_eq_mul]
  rfl

variable [DecidableEq F] {ψ : AddChar F ℂ}

/-- The phase-sensitive comparison detects exactly a quadratic character. -/
theorem Probe.moment_iff (P : Probe L I a) (hF : ringChar F ≠ 2)
    (hψ : ψ.IsPrimitive) (Q R : QuadraticForm F V) :
    moment L Q P.first P.second ψ 1 = moment L R P.first P.second ψ 1 ↔
      quadraticChar F (a Q) = quadraticChar F (a R) := by
  have hv : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hk : (Nat.card (LinearMap.ker P.parameter) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [P.moment_eq, P.moment_eq, one_mul, one_mul, div_left_inj' (pow_ne_zero _ hv),
    mul_right_inj' hk, quadraticSum_eq_iff hF hψ]

/-- The absolute-value comparison detects exactly a zero test. -/
theorem Probe.norm_moment_iff (P : Probe L I a) (hF : ringChar F ≠ 2)
    (hψ : ψ.IsPrimitive) (Q R : QuadraticForm F V) :
    ‖moment L Q P.first P.second ψ 1‖ = ‖moment L R P.first P.second ψ 1‖ ↔
      (a Q = 0 ↔ a R = 0) := by
  have hv : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hk : (Nat.card (LinearMap.ker P.parameter) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [P.moment_eq, P.moment_eq, one_mul, one_mul, norm_div, norm_div, norm_mul, norm_mul,
    div_left_inj' (norm_ne_zero_iff.mpr (pow_ne_zero _ hv)),
    mul_right_inj' (norm_ne_zero_iff.mpr hk), norm_quadraticSum_eq_iff hF hψ]

end PhaseDetection.Glue
