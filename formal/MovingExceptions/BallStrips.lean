import MovingExceptions.TransverseBall
import MovingExceptions.Continuation
import MovingExceptions.Frequencies

/-! The original ball obstruction, at scale 1/M, gives strips of
half-width proportional to 1/M² at all eligible source points. -/
noncomputable section
namespace MovingExceptions.Strips
open Metric
open scoped RealInnerProductSpace
variable {E X W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {k : ℕ} {P : E → X →L[ℝ] Target k} {C : X ≃L[ℝ] X} {T : X →L[ℝ] W}
    {a₀ : E} {M K B H D L : ℝ} {S : Set E} {V : E →L[ℝ] Target k}

theorem continuation_strip [(base P a₀ C).ker.HasOrthogonalProjection]
    (hT : ∀ x, ‖T x‖ = ‖(base P a₀ C).ker.orthogonalProjection x‖)
    (hM : 0 < M) (hC : ‖C.symm.toContinuousLinearMap‖ ≤ K)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (θ : Target k) (hθ : ‖θ‖ ≤ H) (c : W)
    (z : X) (hz : P a₀ z = 0) (hz' : ‖z‖ ≤ 1)
    (Q : E →L[ℝ] X →L[ℝ] Target k)
    (hv : ‖V - Q.flip z‖ ≤ D*M⁻¹)
    (hcell : ∀ a ∈ S, ‖a - a₀‖ ≤ B*M⁻¹)
    (htay : ∀ a ∈ S, ‖P a - P a₀ - Q (a-a₀)‖ ≤ L*‖a-a₀‖^2)
    (hball : ∀ a ∈ S,
      T ((perturbation P a₀ C M a).adjoint θ) ∈ closedBall c M⁻¹) :
    ∃ b, ∀ a ∈ S, |row (coords V) θ.ofLp a - b| ≤ (H*(D*B+L*B^2)+K)*(M^2)⁻¹ := by
  let d := M⁻¹ * ⟪c,T (C.symm z)⟫
  refine ⟨d + row (coords V) θ.ofLp a₀,fun a ha => ?_⟩
  have he := continuation (inv_pos.mpr hM).le hL hD (hcell a ha) hz' hθ (htay a ha) hv
  have hb := scalar_test hT hM hC θ c z hz hz' a (hball a ha)
  rw [add_comm d,← sub_sub,← map_sub,coords_pair]
  apply (abs_sub_le _ ⟪θ,(P a - P a₀) z⟫ _).trans
  rw [add_mul (H*_) K,← inv_pow]
  exact add_le_add he (by simpa only [inv_pow] using hb)

end MovingExceptions.Strips
