import PeakFlat.AffineWindowLaw
import PeakFlat.ActualArray
import Mathlib.Tactic

/-! Combine the true one-factor affine recursions for independent samples.
Each factor may have a different stopping set, indexed by its own finite
type. The unread child distributions remain genuinely independent. -/
noncomputable section
namespace PeakFlat.ArrayFiniteMixture
open MeasureTheory Measure Set Finset Module Complex
open LowPassSchwartz ActualFourierLaw ActualArray SignedFourierTransport
  AffineWindowLaw
open scoped RealInnerProductSpace ENNReal
set_option maxHeartbeats 250000
variable {V W I : Type*} [Fintype I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
local instance : DecidableEq I := Classical.decEq I
variable {J : I→Type*} [∀ i,Fintype (J i)]

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem phase_sum {A : Type*} [Fintype A] (u : W) (v : A→W) :
    phase u (∑ i,v i)=∏ i,phase u (v i) := by
  simp only [phase,sum_inner,Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]

theorem arrayLaw_fourier_finite_mixture
    (ν : Measure V) [IsProbabilityMeasure ν] (L : I→V→L[ℝ] W)
    (p : ∀ i,J i→ℝ) (w : ∀ i,J i→W) (child : ∀ i,J i→V→L[ℝ] W)
    (ρ : ℝ)
    (h : ∀ i ξ, fourier ν ((L i).adjoint ξ)=
      ∑ j,(p i j:ℂ)*phase ξ (w i j)*fourier ν ((child i j).adjoint (ρ • ξ)))
    (ξ : W) :
    fourier (arrayLaw ν L) ξ =
      ∑ f : (∀ i,J i),(((∏ i,p i (f i)) : ℝ):ℂ)*phase ξ (∑ i,w i (f i))*
        fourier (arrayLaw ν (fun i=>child i (f i))) (ρ • ξ) := by
  classical
  let F (i : I) (j : J i) := (p i j:ℂ)*phase ξ (w i j)*fourier ν ((child i j).adjoint (ρ • ξ))
  calc
    _ = ∏ i,fourier ν ((L i).adjoint ξ) := arrayLaw_fourier ν L ξ
    _ = ∏ i,∑ j,F i j := Finset.prod_congr rfl (fun i _=>h i ξ)
    _ = ∑ f : (∀ i,J i),∏ i,F i (f i) := Fintype.prod_sum F
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      simp only [F,phase_sum,arrayLaw_fourier,Complex.ofReal_prod,Finset.prod_mul_distrib]

/-- Each individual mixture is a true probability decomposition; the
combined affine-mixture identity transports the signed inverse cutoff of
the actual independently sampled array. -/
theorem band_arrayLaw_of_finite_child_mixtures
    (ν : Measure V) [IsProbabilityMeasure ν] (L : I→V→L[ℝ] W)
    (p : ∀ i,J i→ℝ) (w : ∀ i,J i→W) (child : ∀ i,J i→V→L[ℝ] W)
    (χ : W→ℂ) (hχ : Integrable χ) {ρ : ℝ} (hρ : 0<ρ) (y : W)
    (hp : ∀ i j,0≤p i j)
    (h : ∀ i,ν.map (L i)=∑ j,ENNReal.ofReal (p i j) • scaleTranslate (ν.map (child i j)) ρ (w i j)) :
    (ρ^finrank ℝ W)⁻¹ •
      (∑ f : (∀ i,J i),(((∏ i,p i (f i)) : ℝ):ℂ)*
        band χ (arrayLaw ν (fun i=>child i (f i))) (ρ⁻¹ • (y-∑ i,w i (f i)))) =
      band (fun ξ=>χ (ρ • ξ)) (arrayLaw ν L) y := by
  classical
  have hf (D : V→L[ℝ] W) (ξ : W) : fourier (ν.map D) ξ=fourier ν (D.adjoint ξ) := by
    rw [fourier_eq_integral,fourier_eq_integral,integral_map D.continuous.measurable.aemeasurable
      (phase_measurable ξ).aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ (fun x=>by simp only [phase,D.adjoint_inner_right])
  have H (i : I) (ξ : W) :
      fourier ν ((L i).adjoint ξ)=
        ∑ j,(p i j:ℂ)*phase ξ (w i j)*fourier ν ((child i j).adjoint (ρ • ξ)) := by
    letI (j : J i) : IsProbabilityMeasure (ν.map (child i j)) :=
      isProbabilityMeasure_map (child i j).continuous.measurable.aemeasurable
    calc
      _ = fourier (ν.map (L i)) ξ := (hf (L i) ξ).symm
      _ = ∑ j,(p i j:ℂ)*phase ξ (w i j)*fourier (ν.map (child i j)) (ρ • ξ) :=
        fourier_scaleTranslate_mixture univ (p i) (fun j=>ν.map (child i j))
          (ν.map (L i)) (w i) (fun j _=>hp i j) ρ (h i) ξ
      _ = _ := Finset.sum_congr rfl (fun j _=>congrArg (fun z=>(p i j:ℂ)*phase ξ (w i j)*z) (hf (child i j) (ρ • ξ)))
  exact band_cutoff_transport (V:=W) (J:=∀ i,J i) univ (fun f=>∏ i,p i (f i))
    (fun f=>arrayLaw ν (fun i=>child i (f i))) (arrayLaw ν L)
    (fun f=>∑ i,w i (f i)) χ hχ hρ y
    (arrayLaw_fourier_finite_mixture ν L p w child ρ H)

#print axioms band_arrayLaw_of_finite_child_mixtures
end PeakFlat.ArrayFiniteMixture
