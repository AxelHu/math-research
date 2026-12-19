import PeakFlat.FourierWeightedWindow
import Mathlib.Tactic

/-! A uniform L¹ comparison of the truncated characteristic symbols gives
uniform positive central values of the signed spatial approximation. -/
noncomputable section
namespace PeakFlat.L1BandComparison
open MeasureTheory Measure Metric Set Module Complex
open LowPassSchwartz ActualFourierLaw SignedFourierTransport
open scoped FourierTransform RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem band_eq_fourier_symbol (χ : V→ℂ) (ν : Measure V) (y : V) :
    band χ ν y=(𝓕 (fun ξ=>χ ξ*fourier ν ξ)) y := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  apply ae_of_all
  intro ξ
  have e : inner ℝ (-y) ξ = -inner ℝ ξ y := by rw [inner_neg_left,real_inner_comm y ξ]
  simp only [phase,e,show -2*Real.pi*inner ℝ ξ y=2*Real.pi*(-inner ℝ ξ y) by ring,smul_eq_mul]
  ring

theorem fourier_distance_le_L1 {f g : V→ℂ} (hf : Integrable f) (hg : Integrable g) (y : V) :
    ‖(𝓕 f) y-(𝓕 g) y‖≤∫ ξ,‖f ξ-g ξ‖ := by
  rw [Real.fourier_eq',Real.fourier_eq']
  let a (ξ : V) := Complex.exp ((↑(-2*Real.pi*inner ℝ ξ y):ℂ)*Complex.I)
  have hA : ∀ ξ,‖a ξ‖=1 := by intro ξ; simp [a,Complex.norm_exp]
  have hC : Continuous a := by unfold a; fun_prop
  have hInt {f : V→ℂ} (h : Integrable f) : Integrable (fun ξ=>a ξ*f ξ) :=
    h.norm.mono' (hC.aestronglyMeasurable.mul h.aestronglyMeasurable)
      (ae_of_all _ (fun ξ=>by change ‖a ξ*f ξ‖≤‖f ξ‖; rw [norm_mul,hA,one_mul]))
  have e :
      (∫ ξ,a ξ*f ξ)-(∫ ξ,a ξ*g ξ) = ∫ ξ,a ξ*(f ξ-g ξ) := by
    rw [←integral_sub (hInt hf) (hInt hg)]
    apply integral_congr_ae
    exact ae_of_all _ (fun ξ=>(mul_sub _ _ _).symm)
  change ‖(∫ ξ,a ξ*f ξ)-(∫ ξ,a ξ*g ξ)‖≤_
  rw [e]
  exact (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (ae_of_all _ (fun ξ=>by
      change ‖a ξ*(f ξ-g ξ)‖=‖f ξ-g ξ‖
      rw [norm_mul,hA,one_mul])))

theorem band_positive_from_symbol_comparison
    (χ : V→ℂ) (hχ : Integrable χ) (ν : Measure V) [IsProbabilityMeasure ν]
    (G : V→ℂ) (hGI : Integrable G) (B : Set V) {c ε : ℝ}
    (hG : ∀ y∈B,c≤((𝓕 G) y).re)
    (hErr : (∫ ξ,‖χ ξ*fourier ν ξ-G ξ‖)≤ε) :
    ∀ y∈B,c-ε≤(band χ ν y).re := by
  intro y hy
  have hI : Integrable (fun ξ=>χ ξ*fourier ν ξ) :=
    hχ.norm.mono' (hχ.aestronglyMeasurable.mul (fourier_continuous ν).aestronglyMeasurable)
      (ae_of_all _ (fun ξ=>by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (fourier_norm_le_one _ _)))
  rw [band_eq_fourier_symbol]
  have hE := (fourier_distance_le_L1 hI hGI y).trans hErr
  have hA := (Complex.abs_re_le_norm _).trans hE
  rw [Complex.sub_re] at hA
  linarith only [(abs_le.mp hA).1,hG y hy]


/-- Quantitative compact-core, Gaussian-tail, annulus decomposition of
the true L¹ error. Only the outermost annulus pays its volume for the
uniform exponential error; the central tail uses the Gaussian envelope. -/
theorem L1_error_core_tail_annulus (f g : V→ℂ) (H : V→ℝ)
    (hf : Integrable f) (hg : Integrable g) (hH : Integrable H)
    {r s R ε η : ℝ} (hn : 0≤η) (hPos : ∀ x,0≤H x)
    (hCore : ∀ x,‖x‖≤r → ‖f x-g x‖≤ε)
    (hgH : ∀ x,‖g x‖≤H x)
    (hTail : ∀ x,r<‖x‖ → ‖x‖≤s → ‖f x‖≤H x)
    (hAnn : ∀ x,s<‖x‖ → ‖x‖≤R → ‖f x‖≤η)
    (hOutside : ∀ x,R<‖x‖ → f x=0) :
    (∫ x,‖f x-g x‖) ≤
      (volume : Measure V).real (closedBall (0:V) r)*ε+
      2*(∫ x in (closedBall (0:V) r)ᶜ,H x)+
      (volume : Measure V).real (closedBall (0:V) R)*η := by
  classical
  let U := closedBall (0:V) r
  let O := closedBall (0:V) R
  let F₁ := U.indicator (fun _=>ε)
  let F₂ := Uᶜ.indicator H
  let F₃ := O.indicator (fun _=>η)
  have hi₁ : Integrable F₁ :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hi₂ : Integrable F₂ := hH.indicator measurableSet_closedBall.compl
  have hi₃ : Integrable F₃ :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hLe (x : V) : ‖f x-g x‖≤F₁ x+2*F₂ x+F₃ x := by
    by_cases hxU : x∈U
    · have h₃ : 0≤F₃ x := Set.indicator_nonneg (fun _ _=>hn) x
      simpa [F₁,F₂,hxU] using (hCore x (mem_closedBall_zero_iff.mp hxU)).trans
        (le_add_of_nonneg_right h₃)
    · have hx : r<‖x‖ := lt_of_not_ge (fun h=>hxU (mem_closedBall_zero_iff.mpr h))
      dsimp only [F₁,F₂]
      rw [Set.indicator_of_notMem hxU, Set.indicator_of_mem hxU,zero_add]
      have h₃ : 0≤F₃ x := Set.indicator_nonneg (fun _ _=>hn) x
      by_cases hxS : ‖x‖≤s
      · exact (norm_sub_le _ _).trans ((add_le_add (hTail x hx hxS) (hgH x)).trans
          (by linarith only [h₃]))
      · by_cases hxO : x∈O
        · have h := (norm_sub_le (f x) (g x)).trans
            (add_le_add (hAnn x (lt_of_not_ge hxS) (mem_closedBall_zero_iff.mp hxO)) (hgH x))
          simp only [F₃,Set.indicator_of_mem hxO]
          linarith only [h,hPos x]
        · have hx' := lt_of_not_ge (fun h=>hxO (mem_closedBall_zero_iff.mpr h))
          rw [hOutside x hx',zero_sub,norm_neg]
          linarith only [hgH x,h₃,hPos x]
  have h := integral_mono (hf.sub hg).norm ((hi₁.add (hi₂.const_mul 2)).add hi₃) hLe
  calc
    _ ≤ ∫ x,F₁ x+2*F₂ x+F₃ x := h
    _ = _ := by
      have E₁ : (∫ x,F₁ x+2*F₂ x+F₃ x)=(∫ x,F₁ x+2*F₂ x)+(∫ x,F₃ x) :=
        integral_add (μ:=volume) (hi₁.add (hi₂.const_mul 2)) hi₃
      have E₂ : (∫ x,F₁ x+2*F₂ x)=(∫ x,F₁ x)+2*(∫ x,F₂ x) := by
        calc
          _ = (∫ x,F₁ x)+(∫ x,2*F₂ x) := integral_add (μ:=volume) hi₁ (hi₂.const_mul 2)
          _ = _ := congrArg ((∫ x,F₁ x)+·) (integral_const_mul (μ:=volume) (2:ℝ) F₂)
      rw [E₁,E₂]
      simp only [F₁,F₂,F₃,integral_indicator_const _ measurableSet_closedBall,
        integral_indicator measurableSet_closedBall.compl,smul_eq_mul,U,O]

#print axioms band_positive_from_symbol_comparison
end PeakFlat.L1BandComparison
