module

public import PricePlane.Packing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrated loss under compression

The direction distribution is arbitrary. The geometric coefficient is
one plus the scaled first radial moment. For a unit-direction law the
first radial moment is one. A Gaussian law may instead be used with a
separate calculation of this moment.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane.Grid

open Real MeasureTheory

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω}
    (x : I → Point) (m : Ω → I → ℕ) (g : Ω → Point)

def raw (R : ℝ) (w : Ω) := ∑ i, projection (g w) (R • x i) * log (m w i)

def grouped (R K ε : ℝ) (w : Ω) :=
  ∑ c, projection (g w) (R • center K ε c) *
    log (packed (groupAt x K ε) (m w) c)

theorem integrated {R K ε : ℝ} {d : I → ℕ}
    (hr : 0 ≤ R) (he : 0 < ε) (hx : ∀ i, Inside K (x i))
    (hm : ∀ w i, 0 < m w i) (hd : ∀ w i, m w i ≤ d i)
    (hg : Integrable (fun w => radius (g w)) μ)
    (h₁ : Integrable (raw x m g R) μ) (h₂ : Integrable (grouped x m g R K ε) μ) :
    |(∫ w, raw x m g R w ∂μ) - (∫ w, grouped x m g R K ε w ∂μ)| ≤
      (∫ w, radius (g w) ∂μ) * (ε*R) * ∑ i, log (d i) := by
  rw [← integral_sub h₁ h₂,← Real.norm_eq_abs,← integral_mul_const,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hg.mul_const _).mul_const _)
  exact Filter.Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs]
    exact moment (m w) x hr he hx (hm w) (hd w) (g w)

theorem total {R K ε scale : ℝ} {d : I → ℕ}
    (hr : 0 ≤ R) (he : 0 < ε) (hx : ∀ i, Inside K (x i))
    (hm : ∀ w i, 0 < m w i) (hd : ∀ w i, m w i ≤ d i)
    (hg : Integrable (fun w => radius (g w)) μ)
    (h₁ : Integrable (raw x m g R) μ) (h₂ : Integrable (grouped x m g R K ε) μ)
    (hs : 0 ≤ scale) :
    (∑ i, length (R • x i) (R • center K ε (groupAt x K ε i)) * log (d i)) +
      scale * |(∫ w, raw x m g R w ∂μ) - (∫ w, grouped x m g R K ε w ∂μ)| ≤
      (1 + scale * ∫ w, radius (g w) ∂μ) * ε * R * ∑ i, log (d i) := by
  exact (add_le_add (transport x hr he hx) (mul_le_mul_of_nonneg_left
    (integrated x m g hr he hx hm hd hg h₁ h₂) hs)).trans_eq (by ring)

end PhasePrices.Plane.Grid
