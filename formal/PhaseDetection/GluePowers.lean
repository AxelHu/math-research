import PhaseDetection.GlueMoments
import PhaseDetection.Rotation

/-!
# Grouped observations of a probe

An odd power preserves the three possible complex values of a probe.
Any positive power, if equal on two forms, gives equality of the norms.
-/

namespace PhaseDetection.Glue

theorem norm_eq_of_pow_eq {x y : ℂ} {d : ℕ} (hd : d ≠ 0) (eq : x^d = y^d) :
    ‖x‖ = ‖y‖ := by
  apply (pow_left_inj₀ (norm_nonneg x) (norm_nonneg y) hd).mp
  rw [← norm_pow, ← norm_pow, eq]

variable {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable [Fintype I] [Fintype V] [Fintype F] [DecidableEq F] {L : J → V →ₗ[F] F}
variable {a : QuadraticForm F V → F} {ψ : AddChar F ℂ}

/-- On each probe, equality after an odd power is equivalent to equality
of the quadratic characters, including the case of a zero coefficient. -/
theorem Probe.odd_moment_iff (P : Probe L I a) (hF : ringChar F ≠ 2)
    (hψ : ψ.IsPrimitive) (Q R : QuadraticForm F V) {d : ℕ} (hd : Odd d) :
    moment L Q P.first P.second ψ 1 ^ d = moment L R P.first P.second ψ 1 ^ d ↔
      quadraticChar F (a Q) = quadraticChar F (a R) := by
  rw [← P.moment_iff hF hψ Q R]
  refine ⟨fun eq => ?_, fun eq => congrArg (· ^ d) eq⟩
  have hz := (P.norm_moment_iff hF hψ Q R).mp (norm_eq_of_pow_eq hd.pos.ne' eq)
  by_cases hq : a Q = 0
  · rw [P.moment_eq, P.moment_eq, hq, hz.mp hq]
  have hr : a R ≠ 0 := mt hz.mpr hq
  have scale : moment L R P.first P.second ψ 1 =
      moment L Q P.first P.second ψ (a R / a Q) := by
    rw [P.moment_eq, P.moment_eq, one_mul, div_mul_cancel₀ _ hq]
  rw [scale] at eq ⊢
  exact (odd_moment_eq_iff L Q P.first P.second ψ one_ne_zero (div_ne_zero hr hq) hd).mp eq

end PhaseDetection.Glue
