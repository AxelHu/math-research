import ConicDetection.Values
import ConicDetection.NearRigidity

/-!
# Exact size of a near-saturated effective test on a conic
-/

namespace ConicDetection

open PhaseDetection

variable {F J I : Type*} [Field F] [Fintype F] [Fintype J] [Fintype I]
variable {p : J → Option F} {π τ : J → Equiv.Perm I} {ψ : AddChar F ℂ}

/-- Seven sites and four copies have the same moment formula as eight.
This includes any effective choice of the second permutations. -/
theorem near_conic_values (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    (hp : Function.Injective p) (hm : 4 ≤ Fintype.card I)
    (hn : (Fintype.card I - 1) * 2 < Fintype.card J) (h : Effective p π τ ψ) :
    moment (read p) (phase F) π τ ψ 0 =
      (Fintype.card F : ℂ)^4 / (Fintype.card F : ℂ)^(3 * Fintype.card I) ∧
    ∀ a : F, a ≠ 0 →
      ‖moment (read p) (phase F) π τ ψ a / moment (read p) (phase F) π τ ψ 0‖ ^ 2 =
        (Fintype.card F : ℝ)⁻¹ := by
  classical
  obtain ⟨c,hc,eq⟩ := near_moment (conic_agreement hp) hn
    (by simp only [Nat.reduceSub, mul_one]; omega) (by omega) h
  exact conic_values_of_line hF hψ hc eq

end ConicDetection
