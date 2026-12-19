import PeakFlat.ActualStoppedIteration
import PeakFlat.WindowCertificateCap
import Mathlib.Tactic

/-! All-scale small-ball cap for the actual array, with an explicit
linear exponent loss from the signed-window error. The hypotheses state
exactly the analytic estimates to be verified for the chosen array
class and cutoff. -/
noncomputable section
namespace PeakFlat.ActualPrefixCap
open MeasureTheory Measure Set Metric Module Finset
open ActualArray SignedFourierTransport ActualStoppedIteration
open FiniteShiftKernel PolynomialBarrierTails WindowCertificateCap
open scoped ENNReal

variable {V W A I : Type*} [Fintype I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
variable {M : ℕ}

theorem prefix_small_ball_from_actual_window
    (ν : Measure V) [IsProbabilityMeasure ν]
    (p : Fin M→ℝ≥0∞) (B₀ : Fin M→V→L[ℝ] V) (w : Fin M→V) (r : Fin M→ℝ)
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>B₀ j x+w j))
    (L : A→I→V→L[ℝ] W) (initial : A→I→ℝ) (N k : ℕ) {ρ : ℝ}
    (hρ : 0<ρ) (hρ₁ : ρ<1)
    (K : ∀ a,(∀ i,choices p B₀ w r L initial N ρ a i)→A)
    (hK : ∀ a f i,L (K a f) i=prefixChild p B₀ w r L initial N ρ a f i)
    (χ : W→ℂ) (hχ : Integrable χ) {e R B C c D : ℝ}
    (he : 0≤e) (he₁ : e≤1) (hB : 0≤B) (hC : 0≤C) (hc : 0<c) (hD : 0≤D)
    (hUnit : ∀ a y,(arrayLaw ν (L a)).real (closedBall y 1)≤B*weight k y)
    (hMax : ∀ a y,(band χ (arrayLaw ν (L a)) y).re≤D)
    (hLow : ∃ U≥0,∀ a y,-U*weight k y≤(band χ (arrayLaw ν (L a)) y).re)
    (hPos : ∀ a y,‖y‖≤R → c≤(band χ (arrayLaw ν (L a)) y).re)
    (hDef : ∀ a y,(1+‖y‖)^k*‖band (fun ξ=>χ (ρ • ξ)) (arrayLaw ν (L a)) y-
      band χ (arrayLaw ν (L a)) y‖≤e)
    (hGlobal : ∀ a y,prefixKernel p B₀ w r L initial N ρ K (fun z=>weight k z.2) (a,y)≤C*weight k y)
    (hTail : ∀ a y,R<‖y‖ →
      prefixKernel p B₀ w r L initial N ρ K (fun z=>weight k z.2) (a,y)≤weight k y/4)
    (hα : 0≤(finrank ℝ W:ℝ)-(((1+4*C)/c)/(-Real.log ρ))*e) :
    ∀ s∈Ioc (0:ℝ) 1,∀ a y,
      (arrayLaw ν (L a)).real (closedBall y s) ≤
        (B*(1+2*((1+4*C)/c)*(D+4))*(ρ⁻¹)^(finrank ℝ W:ℝ))*
        s^((finrank ℝ W:ℝ)-(((1+4*C)/c)/(-Real.log ρ))*e) := by
  let T := prefixKernel p B₀ w r L initial N ρ K
  let F (s : ℝ) (z : A×W) := (arrayLaw ν (L z.1)).real (closedBall z.2 s)
  let g (z : A×W) := (band χ (arrayLaw ν (L z.1)) z.2).re
  have hM : Monotone F := fun s t hst z=> measureReal_mono (closedBall_subset_closedBall hst)
  have hPosT : Monotone T := kernel_mono _ _ _ hρ.le _
  have hRec (s : ℝ) : F (ρ*s)=(ρ^finrank ℝ W) • T (F s) :=
    actual_prefix_kernel_probability p B₀ w r L initial N ρ ν hp hν K hK hρ s
  have hErr (z : A×W) : |T g z-g z|≤e*weight k z.2 := by
    rcases z with ⟨a,y⟩
    have H := actual_prefix_kernel_window p B₀ w r L initial N ρ ν hp hν K hK hρ χ hχ a y
    change |T g (a,y)-g (a,y)|≤e*weight k y
    rw [show T g (a,y)=(band (fun ξ=>χ (ρ • ξ)) (arrayLaw ν (L a)) y).re from H]
    unfold g
    rw [←Complex.sub_re]
    apply (Complex.abs_re_le_norm _).trans
    unfold weight
    rw [←div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hDef a y)
  have hLow' : ∃ U≥0,∀ z : A×W,-U*weight k z.2≤g z := by
    obtain ⟨U,hU,H⟩ := hLow
    exact ⟨U,hU,fun z=>H z.1 z.2⟩
  exact cap_from_signed_window T hPosT hρ hρ₁ (finrank ℝ W) k F hM (fun s _=>hRec s)
    g he he₁ hB hC hc hD hUnit (fun z=>hMax z.1 z.2) hLow' hErr hPos hGlobal hTail hα

#print axioms prefix_small_ball_from_actual_window
end PeakFlat.ActualPrefixCap
