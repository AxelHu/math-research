import TwoLines.Nonlinearity
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Total nonlinearity using the mathlib notion of conformality

No assumption about the orientation of the change of coordinates is needed.
-/

namespace TwoLines

noncomputable section

theorem regular_of_conformal {g : ℂ → ℂ} {V : Set ℂ}
    (hg : ∀ z ∈ V, ConformalAt g z) : RegularChart g V := by
  intro z hz
  obtain ⟨L, hL, hconf⟩ := hg z hz
  have hi : Function.Injective L.toLinearMap := hconf.injective
  have hs := LinearMap.injective_iff_surjective.mp hi
  let E := (LinearEquiv.ofBijective L.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv
  obtain ⟨c, hc, li, heq⟩ := hconf
  refine ⟨E, ‖c‖, norm_pos_iff.mpr hc, hL, ?_⟩
  intro v
  change ‖L v‖ = ‖c‖ * ‖v‖
  rw [heq, ContinuousLinearMap.smul_apply, norm_smul,
    LinearIsometry.coe_toContinuousLinearMap, li.norm_map]

theorem totally_nonlinear (N : ℕ) [NeZero N] (g : ℂ → ℂ)
    (hg : ∀ z ∈ U, ConformalAt g z) :
    ∃ i : Letter N, ¬ ∃ (A : ℂ →L[ℝ] ℂ) (b : ℂ),
      ∀ z ∈ U, g (f i z) = A (g z) + b := by
  exact not_forall.mp (no_affine_chart N (regular_of_conformal hg))

end
end TwoLines
