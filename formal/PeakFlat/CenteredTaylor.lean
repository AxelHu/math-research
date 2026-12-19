import PeakFlat.ActualArray
import PeakFlat.Block
import Mathlib.Tactic

/-! Quantitative centered characteristic expansion for the actual
bounded law and its independent triangular arrays. Comparison with the
matching Gaussian product sums the cubic errors directly, instead of
choosing complex logarithm branches. -/
noncomputable section
namespace PeakFlat.CenteredTaylor
open MeasureTheory Measure Set Metric Real Complex Finset
open LowPassSchwartz ActualFourierLaw ActualArray
open scoped RealInnerProductSpace ENNReal

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

def phaseArg (u x : V) : ℝ := 2*π*inner ℝ x u

def phaseVariance (ν : Measure V) (u : V) : ℝ := ∫ x,(phaseArg u x)^2 ∂ν

def taylorPhase (t : ℝ) : ℂ := Complex.ofReal (1-t^2/2)+(t:ℂ)*Complex.I

theorem complex_phase_taylor {t : ℝ} (ht : |t|≤1) :
    ‖Complex.exp ((t:ℂ)*Complex.I)-taylorPhase t‖≤|t|^3 := by
  let z : ℂ := (t:ℂ)*Complex.I
  have hn : ‖z‖=|t| := by rw [show z=(t:ℂ)*Complex.I from rfl,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
  have H := Complex.exp_bound (x:=z) (n:=3) (hn ▸ ht) (by norm_num)
  have e : (∑ k∈Finset.range 3,z^k/k.factorial)=taylorPhase t := by
    norm_num [taylorPhase,z,Finset.sum_range_succ,Nat.factorial,mul_pow,Complex.I_sq]
    ring
  rw [e,hn] at H
  norm_num at H
  exact H.trans (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (by norm_num))

omit [FiniteDimensional ℝ V] in
theorem centered_fourier_taylor
    (ν : Measure V) [IsProbabilityMeasure ν] (u : V) {b : ℝ} (hb' : b≤1)
    (hBound : ∀ᵐ x ∂ν,|phaseArg u x|≤b)
    (hCenter : (∫ x,phaseArg u x ∂ν)=0) :
    ‖fourier ν u-Complex.ofReal (1-phaseVariance ν u/2)‖≤b^3 := by
  let a := phaseArg u
  have ha : Continuous a := by unfold a phaseArg; fun_prop
  have hA : Integrable a ν := (integrable_const b).mono' ha.aestronglyMeasurable
    (hBound.mono fun x hx=>by simpa only [a,Real.norm_eq_abs] using hx)
  have hQ : Integrable (fun x=>(a x)^2) ν := (integrable_const (b^2)).mono'
    (ha.pow 2).aestronglyMeasurable
    (hBound.mono fun x hx=>by
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx _)
  have hI : Integrable (phase u) ν := (integrable_const (1:ℝ)).mono' (phase_measurable u).aestronglyMeasurable
    (ae_of_all _ fun x=>(phase_norm u x).le)
  let T (x : V) := taylorPhase (a x)
  have hReal : Integrable (fun x=>(1-(a x)^2/2)) ν :=
    (integrable_const (1:ℝ)).sub (hQ.div_const 2)
  have hImag : Integrable (fun x=>(a x:ℂ)*Complex.I) ν := hA.ofReal.mul_const _
  have hTi : Integrable T ν := hReal.ofReal.add hImag
  have e : (∫ x,T x ∂ν)=Complex.ofReal (1-phaseVariance ν u/2) := by
    have eAdd : (∫ x,T x ∂ν)=(∫ x,Complex.ofReal (1-(a x)^2/2) ∂ν)+
        (∫ x,Complex.ofReal (a x)*Complex.I ∂ν) := integral_add hReal.ofReal hImag
    have eMul : (∫ x,Complex.ofReal (a x)*Complex.I ∂ν)=
        (∫ x,Complex.ofReal (a x) ∂ν)*Complex.I :=
      integral_mul_const (μ:=ν) Complex.I (fun x=>Complex.ofReal (a x))
    have eRe : (∫ x,Complex.ofReal (1-(a x)^2/2) ∂ν)=
        Complex.ofReal (∫ x,1-(a x)^2/2 ∂ν) :=
      integral_ofReal (μ:=ν) (f:=fun x=>1-(a x)^2/2)
    have eIm : (∫ x,Complex.ofReal (a x) ∂ν)=Complex.ofReal (∫ x,a x ∂ν) :=
      integral_ofReal (μ:=ν) (f:=a)
    rw [eAdd,eMul,eRe,eIm,show (∫ x,a x ∂ν)=0 from hCenter]
    norm_num only [Complex.ofReal_zero,zero_mul,add_zero]
    congr 1
    have H : (∫ x,1-(a x)^2/2 ∂ν)=(∫ _ : V,(1:ℝ) ∂ν)-(∫ x,(a x)^2/2 ∂ν) :=
      integral_sub (integrable_const _) (hQ.div_const _)
    rw [H,integral_const,probReal_univ,one_smul,integral_div,phaseVariance]
  rw [fourier_eq_integral,← e,← integral_sub hI hTi]
  rw [← mul_one (b^3),← probReal_univ (μ:=ν)]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hBound] with x hx
  change ‖Complex.exp ((a x:ℂ)*Complex.I)-taylorPhase (a x)‖≤b^3
  exact (complex_phase_taylor (hx.trans hb')).trans (pow_le_pow_left₀ (abs_nonneg _) hx _)

omit [FiniteDimensional ℝ V] in
theorem centered_fourier_gaussian
    (ν : Measure V) [IsProbabilityMeasure ν] (u : V) {b : ℝ} (hb : 0≤b) (hb' : b≤1)
    (hBound : ∀ᵐ x ∂ν,|phaseArg u x|≤b)
    (hCenter : (∫ x,phaseArg u x ∂ν)=0) :
    ‖fourier ν u-Complex.ofReal (Real.exp (-phaseVariance ν u/2))‖≤2*b^3 := by
  let q := phaseVariance ν u
  have hL : 0≤q := integral_nonneg (fun _=>sq_nonneg _)
  have hU : q≤b^2 := by
    have hPoint : ∀ᵐ x ∂ν,(phaseArg u x)^2≤b^2 := hBound.mono fun x hx=>by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx _
    have hI : Integrable (fun x=>(phaseArg u x)^2) ν :=
      (integrable_const (b^2)).mono' (by unfold phaseArg; fun_prop)
        (hPoint.mono fun x hx=>by rwa [Real.norm_of_nonneg (sq_nonneg _)])
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono_ae hI (integrable_const (b^2)) hPoint
  have hQ : ‖-q/2‖≤1 := by
    have hh := pow_le_one₀ hb hb' (n:=2)
    rw [Real.norm_of_nonpos (by linarith only [hL])]
    linarith only [hL,hU,hh]
  have hg := Real.norm_exp_sub_one_sub_id_le hQ
  have e : ‖Complex.ofReal (1-q/2)-Complex.ofReal (Real.exp (-q/2))‖=
    ‖Real.exp (-q/2)-1-(-q/2)‖ := by
    rw [← Complex.ofReal_sub,Complex.norm_real,← norm_neg]
    congr 1
    ring
  have hg' : ‖Complex.ofReal (1-q/2)-Complex.ofReal (Real.exp (-q/2))‖≤‖-q/2‖^2 := by
    rw [e]
    exact hg
  have H := (norm_sub_le_norm_sub_add_norm_sub (fourier ν u) (Complex.ofReal (1-q/2))
    (Complex.ofReal (Real.exp (-q/2)))).trans
    (add_le_add (centered_fourier_taylor ν u hb' hBound hCenter) hg')
  rw [Real.norm_of_nonpos (show -q/2≤0 by linarith only [hL])] at H
  have hB4 : (q/2)^2≤b^3 := by
    have hd : q/2 ≤ b^2 := by linarith only [hL,hU]
    have he := pow_le_pow_left₀ (div_nonneg hL (by norm_num)) hd 2
    have hb4 : b^4≤b^3 := by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hb _) hb'
    exact he.trans (by simpa only [← pow_mul] using hb4)
  exact H.trans (by linarith only [hB4])

theorem actual_array_variance_gaussian {J : Type*} [Fintype J] (ν : Measure V) [IsProbabilityMeasure ν]
    (L : J→(V→L[ℝ] W)) (u : W) (b : J→ℝ)
    (hb : ∀ i,0≤b i) (hb' : ∀ i,b i≤1)
    (hBound : ∀ i,∀ᵐ x ∂ν,|phaseArg ((L i).adjoint u) x|≤b i)
    (hCenter : ∀ i,(∫ x,phaseArg ((L i).adjoint u) x ∂ν)=0) :
    ‖fourier (arrayLaw ν L) u-
      Complex.ofReal (Real.exp (-(∑ i,phaseVariance ν ((L i).adjoint u))/2))‖≤2*∑ i,(b i)^3 := by
  classical
  let a (i : J) := fourier ν ((L i).adjoint u)
  let v (i : J) := phaseVariance ν ((L i).adjoint u)
  let g (i : J) := Complex.ofReal (Real.exp (-v i/2))
  have hg : ∀ i,‖g i‖≤1 := by
    intro i
    change ‖Complex.ofReal (Real.exp (-v i/2))‖≤1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    have H : 0≤v i := integral_nonneg (fun _=>sq_nonneg _)
    linarith only [H]
  have eG : (∏ i,g i)=Complex.ofReal (Real.exp (-(∑ i,v i)/2)) := by
    simp only [g,← Complex.ofReal_prod,← Real.exp_sum,← Finset.sum_div,Finset.sum_neg_distrib]
  have H := PeakFlat.phases Finset.univ a g (fun _=>fourier_norm_le_one _ _) hg
  rw [eG] at H
  rw [arrayLaw_fourier]
  refine H.trans (Finset.sum_le_sum (fun i _=>
    centered_fourier_gaussian ν _ (hb i) (hb' i) (hBound i) (hCenter i)) |>.trans_eq ?_)
  rw [Finset.mul_sum]

theorem actual_array_normalized_error {J : Type*} [Fintype J] [Nonempty J]
    (ν : Measure V) [IsProbabilityMeasure ν] (L : J→(V→L[ℝ] W)) (u : W)
    {A : ℝ} (hA : 0≤A) (hA' : A≤Real.sqrt (Fintype.card J))
    (hBound : ∀ i,∀ᵐ x ∂ν,|phaseArg ((L i).adjoint u) x|≤A/Real.sqrt (Fintype.card J))
    (hCenter : ∀ i,(∫ x,phaseArg ((L i).adjoint u) x ∂ν)=0) :
    ‖fourier (arrayLaw ν L) u-
      Complex.ofReal (Real.exp (-(∑ i,phaseVariance ν ((L i).adjoint u))/2))‖≤
      2*A^3/Real.sqrt (Fintype.card J) := by
  let N : ℝ := Fintype.card J
  have hN : 0<N := Nat.cast_pos.mpr Fintype.card_pos
  let R := Real.sqrt N
  have hR : 0<R := Real.sqrt_pos.2 hN
  have hA_1 : A/R≤1 := (div_le_one₀ hR).mpr hA'
  refine (actual_array_variance_gaussian ν L u (fun _=>A/R) (fun _=>div_nonneg hA hR.le)
    (fun _=>hA_1) hBound hCenter).trans_eq ?_
  change 2*(∑ _ : J,(A/R)^3)=2*A^3/R
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,div_pow]
  change 2*(N*(A^3/R^3))=2*A^3/R
  have e : R^2=N := Real.sq_sqrt hN.le
  rw [show R^3=N*R from by rw [pow_succ,e]]
  field_simp

#print axioms actual_array_normalized_error
#print axioms complex_phase_taylor
#print axioms centered_fourier_taylor
#print axioms centered_fourier_gaussian
end PeakFlat.CenteredTaylor
