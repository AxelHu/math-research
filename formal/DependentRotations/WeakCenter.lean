import DependentRotations.WeakMoves
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Centered orbits of a compact group

A net of short ratios and a centered orbit give an explicit norm estimate.
The probability law need not come with a measurable choice of a net word.
The applications use the operator distance on a matrix group and Haar law.
-/

noncomputable section
namespace DependentRotations.Mixing
open MeasureTheory

variable {U G E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Each net point acts as a product of at most M allowed block ratios. -/
def RatioNet (T : U → E ≃ₗᵢ[ℝ] E) (R : G → E → E) (d : G → G → ℝ)
    (M : ℕ) (δ : ℝ) : Prop :=
  ∀ g, ∃ g' l, d g' g ≤ δ ∧ l.length ≤ M ∧ ∀ y, act T l y = R g' y

variable [MeasurableSpace G]

/-- Conditions on the particular orbit being averaged. -/
structure CenteredOrbit (μ : Measure G) (R : G → E → E) (d : G → G → ℝ)
    (y : E) (L : ℝ) : Prop where
  integrable : Integrable (fun g => R g y) μ
  centered : ∫ g, R g y ∂μ = 0
  displacement : ∀ g g', ‖R g y - R g' y‖ ≤ d g g' * L

variable {μ : Measure G} {R : G → E → E} {d : G → G → ℝ}
  {T : U → E ≃ₗᵢ[ℝ] E} {y : E} {L δ : ℝ} {M : ℕ}

theorem RatioNet.approx (hn : RatioNet T R d M δ)
    (ho : CenteredOrbit μ R d y L) (hL : 0 ≤ L) (g : G) :
    ∃ l : List (U × U), l.length ≤ M ∧ ‖act T l y - R g y‖ ≤ δ * L := by
  obtain ⟨g', l, hd, hl, he⟩ := hn g
  refine ⟨l, hl, ?_⟩
  rw [he]
  exact (ho.displacement g' g).trans (mul_le_mul_of_nonneg_right hd hL)

variable [CompleteSpace E] [IsProbabilityMeasure μ]

theorem centered_bound {x : G → E} {B : ℝ} (hi : Integrable x μ)
    (hz : ∫ g, x g ∂μ = 0) (hb : ∀ g, ‖y - x g‖ ≤ B) : ‖y‖ ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun g => y - x g) (C := B) (Filter.Eventually.of_forall hb)
  rw [integral_sub (integrable_const y) hi, hz, sub_zero, integral_const] at h
  simpa using h

variable [Fintype U] {p : U → ℝ} {c : ℝ}

theorem RatioNet.center_bound (hn : RatioNet T R d M δ)
    (hc : 0 < c) (hp : ∀ u, c ≤ p u) (ho : CenteredOrbit μ R d y L)
    (hL : 0 ≤ L) (z : E) :
    ‖y‖ ≤ 2 * (M : ℝ) / Real.sqrt c * Real.sqrt (cost T p y z) + δ * L := by
  refine centered_bound ho.integrable ho.centered ?_
  intro g
  obtain ⟨l, hl, he⟩ := hn.approx ho hL g
  have ht := dist_triangle y (act T l y) (R g y)
  simp only [dist_eq_norm] at ht
  rw [norm_sub_rev y (act T l y)] at ht
  exact ht.trans (add_le_add (net_move_bound T hc hp l hl y z) he)

end DependentRotations.Mixing
