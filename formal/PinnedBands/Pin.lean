import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Squared distances and nondegenerate rotation tangents
The common-kernel and row tests for *every* pin, including a pin outside
the affine span (the orthogonal displacement contributes a constant).
-/

noncomputable section
open scoped RealInnerProductSpace

namespace PinnedBands

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def pinned (p : E) (c : ℝ) (x : E) : ℝ := ‖x - p‖ ^ 2 + c

theorem pin_differential (p : E) (c : ℝ) (x h : E) :
    fderiv ℝ (pinned p c) x h = 2 * ⟪x - p, h⟫ := by
  have H := (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const p).norm_sq.add_const c).fderiv
  unfold pinned
  change fderiv ℝ (fun y => ‖id y - p‖ ^ 2 + c) x h = _
  rw [H]
  simp [two_mul, inner_sub_left]

theorem detects (p : E) (c : ℝ) {v : E} (h : v ≠ 0) :
    0 < fderiv ℝ (pinned p c) (v + p) v := by
  rw [pin_differential, add_sub_cancel_right, real_inner_self_eq_norm_sq]
  have hv := norm_pos_iff.mpr h
  positivity

theorem common_kernel (p : E) (c : ℝ) (V : Submodule ℝ E)
    (h : ∀ x : E, ∀ v ∈ V, fderiv ℝ (pinned p c) x v = 0) :
    V = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  by_contra hne
  exact (detects p c hne).ne (h (v+p) v hv).symm

theorem common_row (p : E) (c : ℝ) (w : E →L[ℝ] ℝ)
    (h : ∀ x : E, x ≠ p → ∃ r : ℝ, w = r • fderiv ℝ (pinned p c) x)
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) (ho : ⟪v,u⟫ = 0) :
    w = 0 := by
  obtain ⟨a,ha⟩ := h (u+p) (by simpa using hu)
  obtain ⟨b,hb⟩ := h (v+p) (by simpa using hv)
  have hwu : w u = 0 := by
    rw [hb, ContinuousLinearMap.smul_apply, pin_differential, add_sub_cancel_right, ho]
    simp
  rw [ha, ContinuousLinearMap.smul_apply, smul_eq_mul] at hwu
  have hz := (mul_eq_zero.mp hwu).resolve_right (detects p c hu).ne'
  rw [ha,hz,zero_smul]

/-- A skew direction moving the normal produces two independent rows.
The conclusion tests a general linear relation, without a basis choice. -/
theorem tangent_independent (A : E →ₗ[ℝ] E)
    (skew : ∀ v : E, ⟪v,A v⟫ = 0)
    {v : E} (moved : A v ≠ 0) {a b : ℝ}
    (h : ∀ x : E, a * ⟪v,x⟫ + b * ⟪A v,x⟫ = 0) :
    a = 0 ∧ b = 0 := by
  have hv : v ≠ 0 := by
    intro e
    exact moved (e ▸ A.map_zero)
  have h1 := h v
  have h2 := h (A v)
  rw [real_inner_comm v (A v), skew, mul_zero, add_zero, real_inner_self_eq_norm_sq] at h1
  rw [skew, mul_zero, zero_add, real_inner_self_eq_norm_sq] at h2
  exact ⟨(mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)),
    (mul_eq_zero.mp h2).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr moved))⟩

end PinnedBands
