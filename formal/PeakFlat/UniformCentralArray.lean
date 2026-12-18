import PeakFlat.CentralArrayGaussian
import PeakFlat.UniformGaussianL1
import Mathlib.Tactic

/-! The uniform positive central part of the original signed inverse
cutoff, using the exact Gaussian of each allowed array and actual laws. -/
noncomputable section
namespace PeakFlat.UniformCentralArray
open MeasureTheory Measure Filter Topology Metric Set Complex Module
open LowPassSchwartz ActualFourierLaw ActualArray CentralArrayGaussian SignedFourierTransport
  ArrayGaussianCovariance UniformGaussianL1
open scoped RealInnerProductSpace ENNReal

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [CompleteSpace W]
  [MeasurableSpace W] [BorelSpace W]

omit [FiniteDimensional ℝ V] in
theorem actual_array_uniform_central_band_and_bound {I A : ℕ→Type*} [∀ n,Fintype (I n)]
    (ν : Measure V) [IsProbabilityMeasure ν] (hMom : MemLp id 2 ν)
    (L : ∀ n,A n→I n→V→L[ℝ] W) (χ : ℕ→W→ℂ) (hχ : ∀ n,Integrable (χ n))
    {a B r : ℝ} (ha : 0<a) (hB : 0<B)
    (hLo : ∀ n x u,a*‖u‖^2 ≤ inner ℝ (gaussianCovariance ν (L n x) u) u)
    (hHi : ∀ n x u,inner ℝ (gaussianCovariance ν (L n x) u) u ≤ B*‖u‖^2)
    (s R η : ℕ→ℝ) (hη : ∀ n,0≤η n)
    (hCore : ∀ R₀ ε : ℝ,0<ε → ∀ᶠ n in atTop,∀ x u,‖u‖≤R₀ →
      ‖χ n u*fourier (arrayLaw ν (L n x)) u-arrayGaussianSymbol ν (L n x) u‖≤ε)
    (hTail : ∀ n x u,‖u‖≤s n →
      ‖χ n u*fourier (arrayLaw ν (L n x)) u‖≤Real.exp (-a*‖u‖^2))
    (hAnn : ∀ n x u,s n<‖u‖ → ‖u‖≤R n → ‖χ n u*fourier (arrayLaw ν (L n x)) u‖≤η n)
    (hOutside : ∀ n u,R n<‖u‖ → χ n u=0)
    (hVolume : Tendsto (fun n=>(volume : Measure W).real (closedBall (0:W) (R n))*η n) atTop (𝓝 0)) :
    ∃ c>0,∃ C>0,∀ᶠ n in atTop,∀ x (y : W),
      ‖band (χ n) (arrayLaw ν (L n x)) y‖≤C ∧
      (‖y‖≤r → c≤(band (χ n) (arrayLaw ν (L n x)) y).re) := by
  let H (u : W) := Real.exp (-a*‖u‖^2)
  have hH : Integrable H := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V:=W) (b:=(a:ℂ)) (by simpa using ha) 0 (0:W)).norm
    simpa only [H,zero_mul,add_zero,Complex.norm_exp,Complex.neg_re,Complex.mul_re,
      Complex.ofReal_re,←Complex.ofReal_pow,Complex.ofReal_im,zero_mul,mul_zero,sub_zero] using h
  let F (n : ℕ) (x : A n) (u : W) := χ n u*fourier (arrayLaw ν (L n x)) u
  let G (n : ℕ) (x : A n) (u : W) := arrayGaussianSymbol ν (L n x) u
  have hFI (n : ℕ) (x : A n) : Integrable (F n x) := by
    refine (hχ n).norm.mono' ((hχ n).aestronglyMeasurable.mul
      (fourier_continuous (arrayLaw ν (L n x))).aestronglyMeasurable) (ae_of_all _ fun u=>?_ )
    change ‖χ n u*fourier (arrayLaw ν (L n x)) u‖≤‖χ n u‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (fourier_norm_le_one _ _)
  have hGI (n : ℕ) (x : A n) : Integrable (G n x) :=
    arrayGaussian_symbol_integrable ν hMom (L n x) ha (hLo n x)
  have hG (n : ℕ) (x : A n) (u : W) : ‖G n x u‖≤H u := by
    simp only [G,H,arrayGaussianSymbol,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hh := hLo n x u
    rw [gaussianCovariance_quadratic ν hMom] at hh
    linarith only [hh]
  let δ := centralLower W a B r/2
  have hδ : 0<δ := div_pos (centralLower_pos (W:=W) hB) (by norm_num)
  let C := δ+(∫ u,H u)+1
  have hIH : 0≤∫ u,H u := integral_nonneg (fun _=>Real.exp_nonneg _)
  have hC : 0<C := by dsimp only [C]; positivity
  refine ⟨δ,hδ,C,hC,?_⟩
  have hE := uniform_L1_of_core_and_annulus F G H hFI hGI hH (fun _=>by positivity)
    s R η hη hCore hG hTail hAnn
    (fun n x u hh=>show χ n u*fourier (arrayLaw ν (L n x)) u=0 from by rw [hOutside n u hh,zero_mul])
    hVolume δ hδ
  filter_upwards [hE] with n hn x y
  constructor
  · have hPoint (u : W) : ‖F n x u‖≤‖F n x u-G n x u‖+H u := by
      calc
        _ = ‖(F n x u-G n x u)+G n x u‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (hG n x u))
    have hSum := integral_mono ((hFI n x).norm) (((hFI n x).sub (hGI n x)).norm.add hH) hPoint
    have hBH := norm_integral_le_integral_norm (μ:=(volume : Measure W)) (fun u : W=>F n x u*phase u (-y))
    simp only [norm_mul,phase_norm,mul_one] at hBH
    change (∫ u,‖F n x u‖) ≤ ∫ u,‖F n x u-G n x u‖+H u at hSum
    have hI : Integrable (fun u=>‖F n x u-G n x u‖) := ((hFI n x).sub (hGI n x)).norm
    rw [integral_add hI hH] at hSum
    change ‖∫ u,F n x u*phase u (-y)‖≤C
    exact hBH.trans (hSum.trans (by dsimp only [C]; linarith only [hn x]))
  · intro hy
    have HH := actual_signed_band_central_lower ν hMom (L n x) (χ n) (hχ n) ha
      (hLo n x) (hHi n x) (hn x) y hy
    exact (show δ=centralLower W a B r-δ by dsimp [δ]; ring).le.trans HH


omit [FiniteDimensional ℝ V] in
theorem actual_array_uniform_central_band {I A : ℕ→Type*} [∀ n,Fintype (I n)]
    (ν : Measure V) [IsProbabilityMeasure ν] (hMom : MemLp id 2 ν)
    (L : ∀ n,A n→I n→V→L[ℝ] W) (χ : ℕ→W→ℂ) (hχ : ∀ n,Integrable (χ n))
    {a B r : ℝ} (ha : 0<a) (hB : 0<B)
    (hLo : ∀ n x u,a*‖u‖^2 ≤ inner ℝ (gaussianCovariance ν (L n x) u) u)
    (hHi : ∀ n x u,inner ℝ (gaussianCovariance ν (L n x) u) u ≤ B*‖u‖^2)
    (s R η : ℕ→ℝ) (hη : ∀ n,0≤η n)
    (hCore : ∀ R₀ ε : ℝ,0<ε → ∀ᶠ n in atTop,∀ x u,‖u‖≤R₀ →
      ‖χ n u*fourier (arrayLaw ν (L n x)) u-arrayGaussianSymbol ν (L n x) u‖≤ε)
    (hTail : ∀ n x u,‖u‖≤s n →
      ‖χ n u*fourier (arrayLaw ν (L n x)) u‖≤Real.exp (-a*‖u‖^2))
    (hAnn : ∀ n x u,s n<‖u‖ → ‖u‖≤R n → ‖χ n u*fourier (arrayLaw ν (L n x)) u‖≤η n)
    (hOutside : ∀ n u,R n<‖u‖ → χ n u=0)
    (hVolume : Tendsto (fun n=>(volume : Measure W).real (closedBall (0:W) (R n))*η n) atTop (𝓝 0)) :
    ∃ c>0,∀ᶠ n in atTop,∀ x (y : W),‖y‖≤r → c≤(band (χ n) (arrayLaw ν (L n x)) y).re := by
  obtain ⟨c,hc,_,_,H⟩ := actual_array_uniform_central_band_and_bound ν hMom L χ hχ
    ha hB hLo hHi s R η hη hCore hTail hAnn hOutside hVolume
  exact ⟨c,hc,H.mono (fun _ hn x y hy=>(hn x y).2 hy)⟩

#print axioms actual_array_uniform_central_band
end PeakFlat.UniformCentralArray
