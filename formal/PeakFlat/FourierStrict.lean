import PeakFlat.ActualMeshRate
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Tactic

/-! For a spanning self-similar law the extremal Fourier height is
strictly below one. Equality forces a single phase on the support;
sufficiently small frequencies cannot wrap around that phase, and a
nondecreasing branch of the true similarity equation reaches the
small-frequency regime without ever hitting zero. -/
noncomputable section
namespace PeakFlat.FourierStrict
open MeasureTheory Measure Set Metric Real Complex Filter
open LowPassSchwartz ActualFourierLaw FrequentPeaks ActualMeshRate
open scoped RealInnerProductSpace ComplexConjugate ENNReal Pointwise

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] in
theorem phase_constant_on_support (ν : Measure V) [IsProbabilityMeasure ν] (ξ : V)
    (h : ‖fourier ν ξ‖=1) :
    ∀ x∈ν.support,phase ξ x=fourier ν ξ := by
  let c := fourier ν ξ
  let G (x : V) := conj c * phase ξ x
  have hG (x : V) : ‖G x‖=1 := by simp only [G,norm_mul,Complex.norm_conj,h,phase_norm,one_mul,c]
  have hCont : Continuous G := by unfold G phase; fun_prop
  have hInt : Integrable G ν :=
    (integrable_const (1:ℝ)).mono' hCont.aestronglyMeasurable (ae_of_all _ (fun x=>(hG x).le))
  have hM : (∫ x,G x ∂ν)=1 := by
    calc
      _ = conj c*(∫ x,phase ξ x ∂ν) := integral_const_mul (μ:=ν) (conj c) (phase ξ)
      _ = 1 := by
        rw [← fourier_eq_integral]
        change conj c*c=1
        rw [mul_comm,Complex.mul_conj,← Complex.sq_norm,show ‖c‖=1 from h]
        norm_num
  let F (x : V) := 1-(G x).re
  have hF (x : V) : 0≤F x := sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (hG x))
  have hFi : Integrable F ν := (integrable_const _).sub hInt.re
  have hZero : (∫ x,F x ∂ν)=0 := by
    have hRe : Integrable (fun x=>(G x).re) ν := hInt.re
    have hEq : (∫ x,(G x).re ∂ν)=(∫ x,G x ∂ν).re := integral_re hInt
    calc
      _ = (∫ _ : V,(1:ℝ) ∂ν)-(∫ x,(G x).re ∂ν) :=
        integral_sub (integrable_const _) hRe
      _ = _ := by rw [integral_const,probReal_univ,one_smul,hEq,hM,Complex.one_re,sub_self]
  have hv : ∀ᵐ x ∂ν,F x=0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hF) hFi).mp hZero
  have hc : IsClosed {x | F x=0} := isClosed_eq (continuous_const.sub (Complex.continuous_re.comp hCont)) continuous_const
  have hSupp := Measure.support_subset_of_isClosed hc hv
  intro x hx
  have hr : (G x).re=1 := (sub_eq_zero.mp (hSupp hx)).symm
  have hn := Complex.norm_sub_one_sq_eq_of_norm_eq_one (hG x)
  rw [hr,sub_self,mul_zero] at hn
  have hG1 : G x=1 := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [hn]))
  have hCn : conj c*c=1 := by
    rw [mul_comm,Complex.mul_conj,← Complex.sq_norm,show ‖c‖=1 from h]
    norm_num
  exact mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr (norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)))
    (hG1.trans hCn.symm)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phase_eq_inner_difference_int {ξ x y : V} (h : phase ξ x=phase ξ y) :
    ∃ k : ℤ,inner ℝ (x-y) ξ=k := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have H := congrArg Complex.im hk
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_im,Complex.I_re,Complex.intCast_re,Complex.intCast_im,
    mul_one,mul_zero,zero_mul,zero_add,add_zero,Complex.mul_re] at H
  norm_num at H
  have hp : 2*π≠0 := by positivity
  refine ⟨k,?_ ⟩
  rw [inner_sub_left]
  apply mul_left_cancel₀ hp
  nlinarith only [H]

omit [FiniteDimensional ℝ V] in
theorem strict_norm_small (ν : Measure V) [IsProbabilityMeasure ν]
    (hSpan : Submodule.span ℝ ((fun z : V×V=>z.1-z.2) '' (ν.support×ˢν.support))=⊤)
    {R : ℝ} (hSupp : ∀ x∈ν.support,‖x‖≤R) {ξ : V} (hξ : ξ≠0)
    (hSmall : (2*R)*‖ξ‖<1) : ‖fourier ν ξ‖<1 := by
  by_contra! hGe
  have hEq := le_antisymm (fourier_norm_le_one ν ξ) hGe
  let P := (innerSL ℝ ξ).toLinearMap
  have hK : (fun z : V×V=>z.1-z.2) '' (ν.support×ˢν.support)⊆LinearMap.ker P := by
    rintro d ⟨⟨u,v⟩,h,rfl⟩
    obtain ⟨k,hk⟩ := phase_eq_inner_difference_int
      ((phase_constant_on_support ν ξ hEq u h.1).trans (phase_constant_on_support ν ξ hEq v h.2).symm)
    have hNorm : ‖u-v‖≤2*R := (norm_sub_le _ _).trans (by linarith only [hSupp u h.1,hSupp v h.2])
    have e := ((abs_real_inner_le_norm (u-v) ξ).trans
      (mul_le_mul_of_nonneg_right hNorm (norm_nonneg ξ))).trans_lt hSmall
    rw [hk] at e
    have hk0 : k=0 := by
      have hA := abs_lt.mp e
      have hLo : (-1:ℤ)<k := by exact_mod_cast hA.1
      have hHi : k<(1:ℤ) := by exact_mod_cast hA.2
      omega
    rw [hk0,Int.cast_zero] at hk
    change inner ℝ ξ (u-v)=0
    rwa [real_inner_comm]
  have hFull := Submodule.span_le.mpr hK
  rw [hSpan] at hFull
  have hSelf : ξ∈LinearMap.ker P := hFull (Submodule.mem_top)
  exact hξ (inner_self_eq_zero.mp hSelf)

theorem strict_norm_all_and_gap {J : Type*}
    (B : Finset J) (p : J→ℝ) (A : J→(V→L[ℝ] V)) (v : J→V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hp : ∀ i∈B,0≤p i)
    (hm : ∑ i∈B,p i=1)
    (hν : ν=∑ i∈B,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+v i))
    (hSpan : Submodule.span ℝ ((fun z : V×V=>z.1-z.2) '' (ν.support×ˢν.support))=⊤)
    {R a b : ℝ} (hR : 0≤R) (hSupp : ∀ x∈ν.support,‖x‖≤R)
    (ha : 0<a) (hb : 0≤b) (hb' : b<1)
    (hLower : ∀ i∈B,∀ ξ,a*‖ξ‖≤‖(A i).adjoint ξ‖)
    (hUpper : ∀ i∈B,∀ ξ,‖(A i).adjoint ξ‖≤b*‖ξ‖) :
    (∀ ξ : V,ξ≠0 → ‖fourier ν ξ‖<1) ∧
      ∃ q<1,∀ ξ : V,1≤‖ξ‖ → ‖fourier ν ξ‖≤q := by
  classical
  choose j hj hg using exists_fourier_non_decreasing_branch B p hp hm (fun i=>(A i).adjoint)
    (fourier ν) (fun i ξ=>phase ξ (v i)) (fun _ _ _=>phase_norm _ _)
    (fourier_similarity_equation B p A v ν hp hν)
  let S (x : V) := (A (j x)).adjoint x
  have hL (x : V) : a*‖x‖≤‖S x‖ := hLower (j x) (hj x) x
  have hU (x : V) : ‖S x‖≤b*‖x‖ := hUpper (j x) (hj x) x
  have strict (ξ : V) (hξ : ξ≠0) : ‖fourier ν ξ‖<1 := by
    have hT := ((tendsto_pow_atTop_nhds_zero_of_lt_one hb hb').mul_const ‖ξ‖).const_mul (2*R)
    rw [zero_mul,mul_zero] at hT
    obtain ⟨n,hn⟩ := (hT.eventually_lt_const zero_lt_one).exists
    have hNe (m : ℕ) : (S^[m]) ξ≠0 := by
      induction m with
      | zero => exact hξ
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact norm_pos_iff.mp ((mul_pos ha (norm_pos_iff.mpr ih)).trans_le (hL _))
    exact (monotone_step_iter S (fun x=>‖fourier ν x‖) hg ξ n).trans_lt
      (strict_norm_small ν hSpan hSupp (hNe n)
        ((mul_le_mul_of_nonneg_left (step_iter_norm S hb hU ξ n) (by positivity)).trans_lt hn))
  refine ⟨strict,?_ ⟩
  by_cases H : ∃ ξ : V,1≤‖ξ‖
  · let K := closedBall (0:V) 1 ∩ {x : V | a≤‖x‖}
    have hK : IsCompact K :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
    have hit (ξ : V) (hξ : 1≤‖ξ‖) : ∃ y∈K,‖fourier ν ξ‖≤‖fourier ν y‖ := by
      obtain ⟨y,hy,hU,hev⟩ := annulus_hit S (fun x=>‖fourier ν x‖) ha hb hb' one_pos hL hU hg ξ hξ
      exact ⟨y,⟨mem_closedBall_zero_iff.mpr hU,by simpa only [mul_one] using hy⟩,hev⟩
    obtain ⟨x,hx⟩ := H
    obtain ⟨y,hy,_⟩ := hit x hx
    obtain ⟨z,hz,hMax⟩ := hK.exists_isMaxOn ⟨y,hy⟩ (fourier_continuous ν).norm.continuousOn
    refine ⟨‖fourier ν z‖, strict z (norm_pos_iff.mp (ha.trans_le hz.2)),?_⟩
    intro ξ hξ
    obtain ⟨u,hu,hle⟩ := hit ξ hξ
    exact hle.trans (hMax hu)
  · exact ⟨0,zero_lt_one,fun ξ hξ=>(H ⟨ξ,hξ⟩).elim⟩

theorem peakHeight_lt_one_of_affine_spanning [Nontrivial V] {J : Type*}
    (B : Finset J) (p : J→ℝ) (A : J→(V→L[ℝ] V)) (v : J→V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hp : ∀ i∈B,0≤p i)
    (hm : ∑ i∈B,p i=1)
    (hν : ν=∑ i∈B,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+v i))
    (hSpan : affineSpan ℝ ν.support=⊤)
    {R a b : ℝ} (hR : 0≤R) (hSupp : ∀ x∈ν.support,‖x‖≤R)
    (ha : 0<a) (hb : 0≤b) (hb' : b<1)
    (hLower : ∀ i∈B,∀ ξ,a*‖ξ‖≤‖(A i).adjoint ξ‖)
    (hUpper : ∀ i∈B,∀ ξ,‖(A i).adjoint ξ‖≤b*‖ξ‖) :
    peakHeight ν<1 := by
  have hS : Submodule.span ℝ ((fun z : V×V=>z.1-z.2) '' (ν.support×ˢν.support))=⊤ := by
    have e : (fun z : V×V=>z.1-z.2) '' (ν.support×ˢν.support)=ν.support-ᵥν.support := by
      ext z
      constructor
      · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
        exact ⟨x,hx,y,hy,rfl⟩
      · rintro ⟨x,hx,y,hy,rfl⟩
        exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
    rw [e,← vectorSpan_def ℝ]
    exact AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ V V hSpan
  obtain ⟨q,hq,H⟩ := (strict_norm_all_and_gap B p A v ν hp hm hν hS hR hSupp ha hb hb' hLower hUpper).2
  have hE : ∀ᶠ ξ in infinity V,‖fourier ν ξ‖≤q :=
    eventually_comap.mpr ((eventually_ge_atTop 1).mono fun _ hw ξ e=>H ξ (e.symm ▸ hw))
  exact (limsup_le_of_le (isCoboundedUnder_le_of_le _ fun _=>norm_nonneg _) hE).trans_lt hq

#print axioms peakHeight_lt_one_of_affine_spanning
#print axioms phase_constant_on_support
#print axioms strict_norm_all_and_gap
end PeakFlat.FourierStrict
