import PeakFlat.CenteredTaylor
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! The actual Fourier inverse of a truncated characteristic function is
transported by the true finite affine mixture with exactly the dilated
frequency window. In particular the defect has no low-frequency part. -/
noncomputable section
namespace PeakFlat.SignedFourierTransport
open MeasureTheory Measure Set Module Finset Complex Filter Topology
open LowPassSchwartz ActualFourierLaw
open scoped RealInnerProductSpace ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def band (χ : V→ℂ) (ν : Measure V) (y : V) : ℂ :=
  ∫ ξ,χ ξ*fourier ν ξ*phase ξ (-y)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phase_scale_and_translate (ρ : ℝ) (hρ : ρ≠0) (ξ w y : V) :
    phase (ρ • ξ) (-(ρ⁻¹ • (y-w)))=phase ξ w*phase ξ (-y) := by
  unfold phase
  rw [←Complex.exp_add]
  congr 1
  simp only [inner_neg_left,real_inner_smul_left,real_inner_smul_right,inner_sub_left]
  rw [show ρ*(ρ⁻¹*(inner ℝ y ξ-inner ℝ w ξ))=inner ℝ y ξ-inner ℝ w ξ by
    rw [←mul_assoc,mul_inv_cancel₀ hρ,one_mul]]
  push_cast
  ring

theorem band_integrand (χ : V→ℂ) (hχ : Integrable χ) (ν : Measure V) [IsProbabilityMeasure ν]
    (y : V) : Integrable (fun ξ=>χ ξ*fourier ν ξ*phase ξ (-y)) := by
  apply hχ.norm.mono' (hχ.aestronglyMeasurable.mul (fourier_continuous ν).aestronglyMeasurable |>.mul
    (show Continuous (fun ξ=>phase ξ (-y)) from by unfold phase; fun_prop).aestronglyMeasurable)
  apply ae_of_all
  intro ξ
  change ‖χ ξ*fourier ν ξ*phase ξ (-y)‖≤‖χ ξ‖
  rw [norm_mul,norm_mul,phase_norm,mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (fourier_norm_le_one _ _)

theorem scaled_band_eq (χ : V→ℂ) (ν : Measure V) {ρ : ℝ} (hρ : 0<ρ) (w y : V) :
    (ρ^finrank ℝ V)⁻¹ • band χ ν (ρ⁻¹ • (y-w))=
      ∫ ξ,χ (ρ • ξ)*fourier ν (ρ • ξ)*(phase ξ w*phase ξ (-y)) := by
  let F (ξ : V) := χ ξ*fourier ν ξ*phase ξ (-(ρ⁻¹ • (y-w)))
  rw [show band χ ν (ρ⁻¹ • (y-w))=∫ ξ,F ξ from rfl]
  calc
    _ = ∫ ξ,F (ρ • ξ) := (Measure.integral_comp_smul_of_nonneg (volume : Measure V) F ρ
      (hR:=hρ.le)).symm
    _ = _ := by
      congr 1
      funext ξ
      simp only [F,phase_scale_and_translate ρ hρ.ne']

theorem band_cutoff_transport {J : Type*} (B : Finset J) (p : J→ℝ)
    (ν : J→Measure V) [∀ j, IsProbabilityMeasure (ν j)] (μ : Measure V)
    (w : J→V) (χ : V→ℂ) (hχ : Integrable χ) {ρ : ℝ} (hρ : 0<ρ) (y : V)
    (hLaw : ∀ ξ,fourier μ ξ=∑ j∈B,(p j:ℂ)*phase ξ (w j)*fourier (ν j) (ρ • ξ)) :
    (ρ^finrank ℝ V)⁻¹ • (∑ j∈B,(p j:ℂ)*band χ (ν j) (ρ⁻¹ • (y-w j))) =
      band (fun ξ=>χ (ρ • ξ)) μ y := by
  let f (j : J) (ξ : V) :=
    (p j:ℂ)*(χ (ρ • ξ)*fourier (ν j) (ρ • ξ)*(phase ξ (w j)*phase ξ (-y)))
  have hInt (j : J) : Integrable (f j) := by
    let F (ξ : V) := χ ξ*fourier (ν j) ξ*phase ξ (-(ρ⁻¹ • (y-w j)))
    have hF : Integrable F := band_integrand χ hχ (ν j) _
    have h := (hF.comp_smul (R:=ρ) hρ.ne').const_mul ((p j:ℝ):ℂ)
    refine h.congr (ae_of_all _ (fun ξ=>?_))
    simp only [F,f,phase_scale_and_translate ρ hρ.ne']
  calc
    _ = ∑ j∈B,(p j:ℂ)*((ρ^finrank ℝ V)⁻¹ • band χ (ν j) (ρ⁻¹ • (y-w j))) := by
      let c : ℂ := Complex.ofReal ((ρ^finrank ℝ V)⁻¹)
      change c*(∑ j∈B,(p j:ℂ)*band χ (ν j) (ρ⁻¹ • (y-w j)))=
        ∑ j∈B,(p j:ℂ)*(c*band χ (ν j) (ρ⁻¹ • (y-w j)))
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _=>mul_left_comm _ _ _)
    _ = ∑ j∈B,∫ ξ,f j ξ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [scaled_band_eq _ _ hρ]
      exact (integral_const_mul (μ:=volume) ((p j:ℝ):ℂ) (fun ξ=>
        χ (ρ • ξ)*fourier (ν j) (ρ • ξ)*(phase ξ (w j)*phase ξ (-y)))).symm
    _ = _ := by
      rw [←integral_finset_sum _ (fun j _=>hInt j)]
      unfold band
      congr 1
      funext ξ
      rw [hLaw,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [f]
      ring

#print axioms scaled_band_eq
#print axioms band_cutoff_transport
end PeakFlat.SignedFourierTransport
