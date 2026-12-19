import PeakFlat.FourierStrict
import PeakFlat.FourierCollision
import Mathlib.Tactic

/-! The actual compact spanning law has positive definite difference
covariance, so its Fourier modulus satisfies the local Gaussian
bound needed for the central region of the approximate fixed point. -/
noncomputable section
namespace PeakFlat.FourierQuadratic
open MeasureTheory Measure Set Metric Real Filter
open LowPassSchwartz ActualFourierLaw FourierCollision
open scoped RealInnerProductSpace ENNReal Pointwise Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem difference_in_support (ν : Measure V) [IsProbabilityMeasure ν]
    {x y : V} (hx : x∈ν.support) (hy : y∈ν.support) :
    x-y∈(differenceLaw ν).support := by
  refine (Measure.mem_support_iff_forall (μ:=differenceLaw ν) (x-y)).2 (fun U hU=>?_ )
  obtain ⟨O,hOU,hO,hm⟩ := _root_.mem_nhds_iff.mp hU
  let f (z : V×V) := z.1-z.2
  have hf : Continuous f := continuous_fst.sub continuous_snd
  have he : f ⁻¹' O ∈ 𝓝 (x,y) :=
    (hf.isOpen_preimage O hO).mem_nhds hm
  obtain ⟨S,hS,T,hT,h_ST⟩ := mem_nhds_prod_iff.mp he
  have hMass : 0<ν.prod ν (S×ˢT) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos ((Measure.mem_support_iff_forall (μ:=ν) x).mp hx _ hS).ne'
      ((Measure.mem_support_iff_forall (μ:=ν) y).mp hy _ hT).ne'
  refine hMass.trans_le ((measure_mono h_ST).trans ?_)
  change (ν.prod ν) (f ⁻¹' O)≤_
  rw [← Measure.map_apply hf.measurable hO.measurableSet]
  exact measure_mono hOU

def quadraticMass (ν : Measure V) (u : V) : ℝ := ∫ x,(inner ℝ x u)^2 ∂ν

omit [FiniteDimensional ℝ V] in
theorem quadraticMass_integrable (σ : Measure V) [IsProbabilityMeasure σ]
    {R : ℝ} (hσ : ∀ᵐ x ∂σ,‖x‖≤R) (u : V) :
    Integrable (fun x=>(inner ℝ x u)^2) σ := by
  refine (integrable_const ((R*‖u‖)^2)).mono' (by fun_prop) ?_
  filter_upwards [hσ] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) _

omit [FiniteDimensional ℝ V] in
theorem quadraticMass_pos (σ : Measure V) [IsProbabilityMeasure σ]
    (hSpan : Submodule.span ℝ σ.support=⊤)
    {R : ℝ} (hσ : ∀ᵐ x ∂σ,‖x‖≤R) {u : V} (hu : u≠0) :
    0<quadraticMass σ u := by
  by_contra! hh
  have h0 : quadraticMass σ u=0 := le_antisymm hh (integral_nonneg (fun _=>sq_nonneg _))
  have hAE := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun x=>sq_nonneg (inner ℝ x u)))
    (quadraticMass_integrable σ hσ u)).mp h0
  let L := (innerSL ℝ u).toLinearMap
  have hc : IsClosed {x : V | inner ℝ x u=0} := isClosed_eq (by fun_prop) continuous_const
  have hs : σ.support⊆LinearMap.ker L := by
    intro x hx
    have H := Measure.support_subset_of_isClosed hc (hAE.mono (fun z hz=>by
      change (inner ℝ z u)^2=0 at hz
      exact eq_zero_of_pow_eq_zero hz)) hx
    change inner ℝ u x=0
    rw [real_inner_comm]
    exact H
  have ht := Submodule.span_le.mpr hs
  rw [hSpan] at ht
  exact hu (inner_self_eq_zero.mp (show u∈LinearMap.ker L from ht Submodule.mem_top))

theorem quadraticMass_uniform [Nontrivial V] (σ : Measure V) [IsProbabilityMeasure σ]
    (hSpan : Submodule.span ℝ σ.support=⊤)
    {R : ℝ} (hσ : ∀ᵐ x ∂σ,‖x‖≤R) :
    ∃ c>0,∀ u : V,c*‖u‖^2≤quadraticMass σ u := by
  have hCont : ContinuousOn (quadraticMass σ) (sphere (0:V) 1) := by
    refine continuousOn_of_dominated (bound:=fun _=>R^2) (fun u _=>by fun_prop) ?_
      (integrable_const _) (ae_of_all _ (fun x=>(show Continuous (fun u : V=>(inner ℝ x u)^2) by fun_prop).continuousOn))
    intro u hu
    have hNorm := mem_sphere_zero_iff_norm.mp hu
    filter_upwards [hσ] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans (by rw [hNorm,mul_one]; exact hx)) _
  have hNon : (sphere (0:V) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨z,hz,hMin⟩ := (isCompact_sphere (0:V) 1).exists_isMinOn hNon hCont
  have hz1 := mem_sphere_zero_iff_norm.mp hz
  have hz0 : z≠0 := norm_pos_iff.mp (hz1.symm ▸ zero_lt_one)
  refine ⟨quadraticMass σ z,quadraticMass_pos σ hSpan hσ hz0,fun u=>?_ ⟩
  by_cases hu : u=0
  · simp [hu,quadraticMass]
  have hu0 := norm_pos_iff.mpr hu
  let v := ‖u‖⁻¹ • u
  have hv : v∈sphere (0:V) 1 := by
    rw [mem_sphere_zero_iff_norm]
    dsimp only [v]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hu0.le),inv_mul_cancel₀ hu0.ne']
  have heq : u=‖u‖ • v := by dsimp only [v]; rw [smul_smul,mul_inv_cancel₀ hu0.ne',one_smul]
  have hQ : quadraticMass σ u=‖u‖^2*quadraticMass σ v := by
    unfold quadraticMass
    have e (x : V) : (inner ℝ x u)^2=‖u‖^2*(inner ℝ x v)^2 := by
      have t := congrArg (inner ℝ x) heq
      rw [real_inner_smul_right] at t
      rw [t,mul_pow]
    simp_rw [e]
    exact integral_const_mul _ _
  rw [hQ,mul_comm (quadraticMass σ z)]
  exact mul_le_mul_of_nonneg_left (hMin hv) (sq_nonneg _)

theorem squared_modulus_local_bound (ν : Measure V) [IsProbabilityMeasure ν]
    {R : ℝ} (hσ : ∀ᵐ x ∂differenceLaw ν,‖x‖≤R)
    (u : V) (hu : 2*R*‖u‖≤1) :
    ‖fourier ν u‖^2≤1-8*quadraticMass (differenceLaw ν) u := by
  let σ := differenceLaw ν
  let F (x : V) := Real.cos (2*π*inner ℝ x u)
  have hI : Integrable (phase u) σ := (integrable_const (1:ℝ)).mono'
    (phase_measurable u).aestronglyMeasurable (ae_of_all _ (fun x=>(phase_norm u x).le))
  have e : ‖fourier ν u‖^2=∫ x,F x ∂σ := by
    have H := congrArg Complex.re (fourier_differenceLaw ν u)
    rw [Complex.ofReal_re,fourier_eq_integral] at H
    have hE : (∫ x,(phase u x).re ∂σ)=(∫ x,phase u x ∂σ).re := integral_re hI
    refine H.symm.trans (hE.symm.trans (integral_congr_ae (ae_of_all _ (fun x=>?_))))
    simp [phase,F,Complex.exp_re]
  rw [e]
  have hFi : Integrable F σ := (integrable_const (1:ℝ)).mono' (by dsimp only [F]; fun_prop)
    (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs,F] using Real.abs_cos_le_one _))
  have hM := quadraticMass_integrable σ hσ u
  have hPoint : ∀ᵐ x ∂σ,F x≤1-8*(inner ℝ x u)^2 := by
    filter_upwards [hσ] with x hx
    have H := (abs_real_inner_le_norm x u).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    have hArg : |2*π*inner ℝ x u|≤π := by
      rw [abs_mul,abs_of_nonneg (show 0≤2*π by positivity)]
      nlinarith only [hu,Real.pi_pos,mul_le_mul_of_nonneg_left H (show 0≤2*π by positivity),
        mul_le_mul_of_nonneg_left hu Real.pi_pos.le]
    have Hc := Real.cos_le_one_sub_mul_cos_sq hArg
    dsimp only [F]
    convert Hc using 2; field_simp [Real.pi_ne_zero]; ring
  have H := integral_mono_ae hFi ((integrable_const (1:ℝ)).sub (hM.const_mul 8)) hPoint
  have eR : (∫ x : V,1-8*(inner ℝ x u)^2 ∂σ)=1-8*quadraticMass σ u := by
    calc
      _ = (∫ _ : V,(1:ℝ) ∂σ)-(∫ x,8*(inner ℝ x u)^2 ∂σ) :=
        integral_sub (integrable_const _) (hM.const_mul 8)
      _ = _ := by rw [integral_const,probReal_univ,one_smul,integral_const_mul,quadraticMass]
  exact H.trans_eq eR

theorem actual_fourier_gaussian_near_origin [Nontrivial V]
    (ν : Measure V) [IsProbabilityMeasure ν]
    (hSpan : Submodule.span ℝ ((fun z : V×V=>z.1-z.2) '' (ν.support×ˢν.support))=⊤)
    {R : ℝ} (hR : 0≤R) (hσ : ∀ᵐ x ∂differenceLaw ν,‖x‖≤R) :
    ∃ c>0,∃ r>0,∀ u : V,‖u‖≤r → ‖fourier ν u‖≤Real.exp (-c*‖u‖^2) := by
  let σ := differenceLaw ν
  have hFull : Submodule.span ℝ σ.support=⊤ := by
    apply top_unique
    rw [← hSpan]
    exact Submodule.span_mono (by
      rintro z ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      exact difference_in_support ν hx hy)
  obtain ⟨c,hc,h⟩ := quadraticMass_uniform σ hFull hσ
  let r := (2*R+1)⁻¹
  have hr : 0<r := inv_pos.mpr (by positivity)
  refine ⟨4*c,mul_pos (by norm_num) hc,r,hr,fun u hu=>?_⟩
  have hu' : 2*R*‖u‖≤1 := by
    have H := mul_le_mul_of_nonneg_left hu (show 0≤2*R by positivity)
    exact H.trans ((mul_le_mul_of_nonneg_right (show 2*R≤2*R+1 by linarith) hr.le).trans_eq
      (mul_inv_cancel₀ (show 2*R+1≠0 by positivity)))
  have b := squared_modulus_local_bound ν hσ u hu'
  have M : ‖fourier ν u‖^2 ≤ 1+(-8*c*‖u‖^2) := by
    have e := mul_le_mul_of_nonneg_left (h u) (show (0:ℝ)≤8 by norm_num)
    nlinarith only [b,e]
  have he : Real.exp (-8*c*‖u‖^2)=(Real.exp (-(4*c)*‖u‖^2))^2 := by
    calc
      _ = Real.exp (-(4*c)*‖u‖^2 + (-(4*c)*‖u‖^2)) := congrArg Real.exp (by ring)
      _ = _ := (Real.exp_add _ _).trans (pow_two _).symm
  have eE : 1+(-8*c*‖u‖^2)≤Real.exp (-8*c*‖u‖^2) := by
    simpa only [add_comm] using Real.add_one_le_exp (-8*c*‖u‖^2)
  have W := M.trans eE
  rw [he] at W
  exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp W

#print axioms actual_fourier_gaussian_near_origin
#print axioms difference_in_support
#print axioms quadraticMass_uniform
#print axioms squared_modulus_local_bound
end PeakFlat.FourierQuadratic
