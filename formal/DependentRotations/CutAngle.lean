import DependentRotations.CutSubspace
import DependentRotations.Opposite

/-! The joint law at a cut dominates a multiple of the product law.
Apply this domination to squared distances and use centering. -/

noncomputable section
namespace DependentRotations.Mass

open scoped InnerProductSpace
open Submodule

variable {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (p : Mass Ω) (T : Ω → E ≃ₗᵢ[ℝ] E)

/-- The word formed from the past of one independent sample and the
future of a second one has probability measure at most δ⁻¹ times p. -/
def Dominates (s : Ω → Ω → Ω) (δ : ℝ) : Prop :=
  ∀ f : Ω → ℝ, (∀ w, 0 ≤ f w) →
    δ * (∑ v, p.val v * ∑ w, p.val w * f (s w v)) ≤ ∑ w, p.val w * f w

theorem independent_cost {x : Sample Ω E} (hx : x ∈ (p.common T)ᗮ)
    (y : Sample Ω E) :
    (∑ v, p.val v * ∑ w, p.val w * ‖p.read T x w - p.read T y v‖ ^ 2) =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have step (z : E) :
      ∑ w, p.val w * ‖p.read T x w - z‖ ^ 2 = ‖x‖ ^ 2 + ‖z‖ ^ 2 := by
    have h := congrArg (fun t => inner ℝ t z) (p.centered T hx)
    simp only [avg, sum_inner, real_inner_smul_left, inner_zero_left] at h
    simp only [norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul, p.one, one_mul]
    rw [p.sq_read T x]
    have hz : (∑ w, p.val w * (2 * inner ℝ (p.read T x w) z)) = 0 := by
      simp_rw [mul_left_comm (p.val _) (2 : ℝ)]
      rw [← Finset.mul_sum, h, mul_zero]
    rw [hz, sub_zero]
  simp_rw [step, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.one, one_mul]
  rw [p.sq_read T y]

variable {p} {s : Ω → Ω → Ω} {δ : ℝ}

theorem Dominates.sq_angle (hd : p.Dominates s δ)
    {x y : Sample Ω E} (hx : x ∈ p.past T s) (hy : y ∈ p.future T s)
    (hk : x ∈ (p.common T)ᗮ) :
    2 * inner ℝ x y ≤ (1 - δ) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := hd (fun w => ‖p.read T (x - y) w‖ ^ 2) (fun _ => sq_nonneg _)
  rw [← p.sq_read T, norm_sub_sq_real] at h
  change ∀ w v, p.read T x (s w v) = p.read T x w at hx
  change ∀ w v, p.read T y (s w v) = p.read T y v at hy
  simp only [read_sub, hx, hy] at h
  rw [p.independent_cost T hk y] at h
  linarith

theorem Dominates.angle (hd : p.Dominates s δ) :
    AngleBound (p.past T s) (p.future T s) (p.common T) (1 - δ) := by
  intro x hx hk y hy _
  by_cases h0 : x = 0
  · simp [h0]
  by_cases h1 : y = 0
  · simp [h1]
  have h := hd.sq_angle T ((p.past T s).smul_mem ‖y‖ hx)
    ((p.future T s).smul_mem ‖x‖ hy) ((p.common T)ᗮ.smul_mem ‖y‖ hk)
  rw [real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)] at h
  apply le_of_mul_le_mul_left _ (mul_pos (norm_pos_iff.mpr h0) (norm_pos_iff.mpr h1))
  linarith

end DependentRotations.Mass
