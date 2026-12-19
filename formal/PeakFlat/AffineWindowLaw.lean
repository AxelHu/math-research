import PeakFlat.SignedFourierTransport
import Mathlib.Tactic

/-! The signed cutoff transport is an exact identity for a real measure
mixture of scaled, translated, possibly different child laws. -/
noncomputable section
namespace PeakFlat.AffineWindowLaw
open MeasureTheory Measure Set Finset Module
open LowPassSchwartz ActualFourierLaw SignedFourierTransport
open scoped RealInnerProductSpace ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def scaleTranslate (ν : Measure V) (ρ : ℝ) (w : V) : Measure V :=
  ν.map (fun x=>ρ • x+w)

theorem fourier_scaleTranslate (ν : Measure V) [IsFiniteMeasure ν] (ρ : ℝ) (w ξ : V) :
    fourier (scaleTranslate ν ρ w) ξ=phase ξ w*fourier ν (ρ • ξ) := by
  let A : V→L[ℝ] V := ρ • ContinuousLinearMap.id ℝ V
  have H : A.adjoint ξ=ρ • ξ := by
    apply ext_inner_left ℝ
    intro x
    rw [A.adjoint_inner_right]
    change inner ℝ (ρ • x) ξ=inner ℝ x (ρ • ξ)
    rw [real_inner_smul_left,real_inner_smul_right]
  exact (fourier_affine ν A w ξ).trans (congrArg (fun v=>phase ξ w*fourier ν v) H)

theorem fourier_scaleTranslate_mixture {J : Type*} (B : Finset J) (p : J→ℝ)
    (ν : J→Measure V) [∀ j, IsProbabilityMeasure (ν j)] (μ : Measure V)
    (w : J→V) (hp : ∀ j∈B,0≤p j) (ρ : ℝ)
    (hμ : μ=∑ j∈B,ENNReal.ofReal (p j) • scaleTranslate (ν j) ρ (w j)) (ξ : V) :
    fourier μ ξ=∑ j∈B,(p j:ℂ)*phase ξ (w j)*fourier (ν j) (ρ • ξ) := by
  let m (j : J) := scaleTranslate (ν j) ρ (w j)
  let q (j : J) := ENNReal.ofReal (p j) • m j
  have hInt : ∀ j∈B, Integrable (phase ξ) (q j) := by
    intro j _
    letI : IsFiniteMeasure (m j) := isFiniteMeasure_map (ν j) _
    have hh : Integrable (phase ξ) (m j) :=
      (integrable_const (1:ℝ)).mono' (phase_measurable ξ).aestronglyMeasurable
        (ae_of_all _ fun x=>(phase_norm ξ x).le)
    exact hh.smul_measure ENNReal.ofReal_ne_top
  rw [fourier_eq_integral,hμ]
  change (∫ x,phase ξ x ∂(∑ j∈B,q j))=_
  rw [integral_finset_sum_measure hInt]
  apply Finset.sum_congr rfl
  intro j hj
  change (∫ x,phase ξ x ∂(ENNReal.ofReal (p j) • m j))=_
  rw [integral_smul_measure,ENNReal.toReal_ofReal (hp j hj)]
  change (p j:ℂ)*(∫ x,phase ξ x ∂(m j))=_
  rw [←fourier_eq_integral,show m j=scaleTranslate (ν j) ρ (w j) from rfl,
    fourier_scaleTranslate,mul_assoc]

theorem band_of_genuine_affine_mixture {J : Type*} (B : Finset J) (p : J→ℝ)
    (ν : J→Measure V) [∀ j,IsProbabilityMeasure (ν j)] (μ : Measure V)
    (w : J→V) (hp : ∀ j∈B,0≤p j) (χ : V→ℂ) (hχ : Integrable χ)
    {ρ : ℝ} (hρ : 0<ρ) (y : V)
    (hμ : μ=∑ j∈B,ENNReal.ofReal (p j) • scaleTranslate (ν j) ρ (w j)) :
    (ρ^finrank ℝ V)⁻¹ • (∑ j∈B,(p j:ℂ)*band χ (ν j) (ρ⁻¹ • (y-w j))) =
      band (fun ξ=>χ (ρ • ξ)) μ y :=
  band_cutoff_transport B p ν μ w χ hχ hρ y
    (fourier_scaleTranslate_mixture B p ν μ w hp ρ hμ)

#print axioms band_of_genuine_affine_mixture
end PeakFlat.AffineWindowLaw
