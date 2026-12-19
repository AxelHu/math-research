import PeakCoeff.Digits.Height
import PeakCoeff.Link.AmbientPeaks

/-! The peak set of the digit law, using the same ambient definition as
the general localization theorem. The annular count includes both signs. -/

noncomputable section
namespace PeakDigits
open PeakLink MeasureTheory PeakFlat.ActualFourierLaw PeakFlat.ActualMeshRate Set Filter Topology

def dilation (s : ℕ) : ℝ →L[ℝ] ℝ := (s:ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ

theorem dilation_pow (s n : ℕ) (x : ℝ) :
    (dilation s ^ n) x = x/(s:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,ih,pow_succ,←div_div]
    simp [dilation,div_eq_mul_inv,mul_comm]

def representatives (s : ℕ) (ν : Measure ℝ) (a : ℝ) : Set ℝ :=
  {v ∈ ambientPeaks (fourier ν) (peakHeight ν) (dilation s) | a < |v| ∧ |v| < s*a}

namespace Law
variable {s : ℕ} {p : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] (H : Law s p ν)
include H

theorem peak_iff (v : ℝ) :
    v ∈ ambientPeaks (fourier ν) (peakHeight ν) (dilation s) ↔ OnOrbit s v := by
  have hs := H.pos
  rw [H.height]
  constructor
  · rintro ⟨hv,x,N,hN,hx,ht⟩
    apply (H.orbit_iff hv).mp
    intro n
    simp only [dilation_pow] at ht
    have hu := ((fourier_continuous ν).continuousAt.tendsto.comp
      (ht.const_mul ((s:ℝ)^n))).norm
    apply le_of_tendsto_of_tendsto hx hu
    filter_upwards [hN.eventually (eventually_ge_atTop n)] with j hj
    have hl := H.antitone_orbit (x j/(s:ℝ)^N j) hj
    dsimp only at hl
    rw [mul_div_cancel₀ _ (by positivity : (s:ℝ)^N j≠0)] at hl
    exact hl
  · intro h
    have hv : v≠0 := by
      obtain ⟨N,m,he⟩ := h
      rintro rfl
      simp only [abs_zero,mul_zero] at he
      exact (pow_ne_zero m hs.ne') he.symm
    refine ⟨hv,fun j => (s:ℝ)^j*v,id,tendsto_id,?_,?_⟩
    · exact tendsto_const_nhds.congr' ((H.powers_on_orbit h).mono (fun _ he => he.symm))
    · simp only [dilation_pow,id_eq,mul_div_cancel_left₀ _ (pow_ne_zero _ hs.ne')]
      exact tendsto_const_nhds

theorem two_representatives {a : ℝ} (ha : 1/(s:ℝ)<a) (ha' : a<1) :
    representatives s ν a = {1,-1} := by
  have hs := H.pos
  have h1 : 1<(s:ℝ)*a := (div_lt_iff₀' hs).1 ha
  ext v
  rw [representatives,mem_setOf_eq,H.peak_iff,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨h,hl,hu⟩
    have he := unique_scale H.large h (ha.trans hl)
      (hu.trans (mul_lt_of_lt_one_right hs ha'))
    exact (abs_eq zero_le_one).1 he
  · intro h
    have he := (abs_eq zero_le_one).2 h
    exact ⟨⟨0,0,by rw [he,pow_zero,mul_one]⟩,by rw [he]; exact ⟨ha',h1⟩⟩

theorem count {a : ℝ} (ha : 1/(s:ℝ)<a) (ha' : a<1) :
    (representatives s ν a).ncard = 2 := by
  rw [H.two_representatives ha ha']
  exact Set.ncard_pair (by norm_num : (1:ℝ)≠ -1)

theorem height_strict : peakHeight ν < 1 := by
  have hs := H.pos
  have he : residual (0:ℝ) < residual (1/(s:ℝ)^(0+1)) := by
    rw [residual_small (H.inverse_small _),residual_small (by norm_num : |(0:ℝ)|<1/2)]
    rw [abs_zero]
    positivity
  have hl := mask_strict H.positive H.less he
  rw [show mask p 0=1 by simpa using mask_int p 0, norm_one] at hl
  rw [H.height]
  conv_lhs => rw [show (1:ℝ)=1/(s:ℝ)^0 by simp,H.scale]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (fourier_norm_le_one ν _)) hl

end Law
end PeakDigits
