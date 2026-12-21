import PhaseDetection.TwoScale
import PhaseDetection.TwoRows
import PhaseDetection.ThreeRows
import PhaseDetection.GlueMoments
import PhaseDetection.Circuits

/-!
# Detection and square-class separation on an exposed line

In a connected configuration, a nonhidden form is detected by two
copies. For different nonzero square classes the least order is three.
-/

namespace PhaseDetection

open Glue

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable [Fintype F] [DecidableEq F] [Fintype V] [Fintype J]
variable {L : J → V →ₗ[F] F} {Q : QuadraticForm F V} {ψ : AddChar F ℂ}

/-- Detection and separation are different tasks even on a single line. -/
theorem exposed_orders (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hdim : 2 ≤ Module.finrank F V) (hc : Connected L)
    (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive) (hq : ¬Hidden L Q)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hne : quadraticChar F a ≠ quadraticChar F b) :
    (∃ π τ : J → Equiv.Perm (Fin 2), moment L Q π τ ψ 1 ≠ moment L Q π τ ψ 0) ∧
    (∀ k ≤ 2, ∀ π τ : J → Equiv.Perm (Fin k), moment L Q π τ ψ a = moment L Q π τ ψ b) ∧
    (∃ π τ : J → Equiv.Perm (Fin 3), moment L Q π τ ψ a ≠ moment L Q π τ ψ b) := by
  refine ⟨?_, fun k hk π τ => moment_small_scale L Q π τ ψ hF hk ha hb, ?_⟩
  · by_contra! h
    exact hq ((hidden_iff_two_moments hinj hF hψ).mpr h)
  obtain ⟨f, ⟨k, hk, ⟨P⟩⟩, hn⟩ := exposed_probe hinj (hc.wiring hinj hdim) hq
  have hv : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hl : (Nat.card (LinearMap.ker P.parameter) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have sep : moment L Q P.first P.second ψ a ≠ moment L Q P.first P.second ψ b := by
    rw [Ne, P.moment_eq, P.moment_eq, div_left_inj' (pow_ne_zero _ hv),
      mul_right_inj' hl, quadraticSum_scale_eq_iff hF hψ _ _ hn]
    exact hne
  have eq : k = 3 := by
    by_contra h
    exact sep (moment_small_scale L Q _ _ ψ hF (by omega) ha hb)
  subst k
  exact ⟨P.first, P.second, sep⟩

end PhaseDetection
