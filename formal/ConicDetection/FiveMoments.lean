import ConicDetection.BoundaryMoment
import ConicDetection.FiveValues
import ConicDetection.Five
import ConicDetection.Values

/-!
# The two different observable sizes at five sites
-/

namespace ConicDetection.Three

open PhaseDetection

variable {F J : Type*} [Field F] [Fintype F] [Fintype J]
variable {p : J → Option F} {π τ : J → S3} {ψ : AddChar F ℂ}

theorem five_equal_moments (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    (hn : Fintype.card J = 5) (hp : Function.Injective p) (hπ : Function.Injective π) :
    moment (read p) (phase F) π π ψ 0 =
      (Fintype.card F : ℂ)^5 / (Fintype.card F : ℂ)^9 ∧
    ∀ a : F, a ≠ 0 → moment (read p) (phase F) π π ψ a /
      moment (read p) (phase F) π π ψ 0 = (Fintype.card F : ℂ)⁻¹ := by
  obtain ⟨c,E,hc,he,_⟩ := five_sites_plane hF hn hp hπ
  obtain ⟨h0,hr⟩ := split_moment (L := read p) (Q := phase F) (π := π) (τ := π)
    hψ E.toEquiv hc he
  refine ⟨?_,hr⟩
  have hcard : (Fintype.card (Quad F) : ℂ) = (Fintype.card F : ℂ)^3 := by
    simp [Quad, Fintype.card_prod]
    ring
  rw [h0, hcard, Fintype.card_fin, ← pow_mul, ← pow_add]

theorem five_different_moments (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    (hn : Fintype.card J = 5) (hp : Function.Injective p) (heff : Effective p π τ ψ)
    (hne : τ ≠ π) :
    moment (read p) (phase F) π τ ψ 0 =
      (Fintype.card F : ℂ)^4 / (Fintype.card F : ℂ)^9 ∧
    ∀ a : F, a ≠ 0 →
      ‖moment (read p) (phase F) π τ ψ a / moment (read p) (phase F) π τ ψ 0‖ ^ 2 =
        (Fintype.card F : ℝ)⁻¹ := by
  obtain ⟨c,E,hc,he,_⟩ := five_sites_line hF hn hp ((five_sites_iff hF hψ hn hp).mp heff) hne
  exact conic_values_of_line hF hψ hc (moment_of_parametrization E.toEquiv he ψ)

end ConicDetection.Three
