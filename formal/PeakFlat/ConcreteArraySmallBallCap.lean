import PeakFlat.FamilySpatialBounds
import PeakFlat.ActualPrefixCap
import PeakFlat.ActualWindowBound
import PeakFlat.ExponentialStrongDefect
import Mathlib.Tactic

/-! The actual all-scale concentration proposition for the manuscript's
normalized scaled-isometry block arrays. The same constants work at
every number of copies, for every admissible array, center and radius. -/
noncomputable section
namespace PeakFlat.ConcreteArraySmallBallCap
open MeasureTheory Measure Filter Metric Module Set Topology
open ActualArray ActualFourierLaw ActualMeshRate FourierCollision CenteredTaylor
open NormalizedSimilarityFamily NormalizedFamilyEnergy FamilyCentralEnvelope FamilySpatialBounds
open ActualPrefixCap ScaledSimilarityClosure StrongAnnulusWitness ExponentialStrongDefect
open PolynomialBarrierTails ActualWindowBound ScaledCutoffDerivatives SignedFourierTransport
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

variable {V W I : Type*} [Fintype I] [Nonempty I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [Nontrivial V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [Nontrivial W] [CompleteSpace W]
  [MeasurableSpace W] [BorelSpace W]

set_option maxHeartbeats 1500000 in
theorem concrete_array_small_ball_cap {J : ℕ}
    (ν : Measure V) [IsProbabilityMeasure ν]
    (p : Fin J→ℝ≥0∞) (A : Fin J→V→L[ℝ] V) (w : Fin J→V) (r : Fin J→ℝ)
    (hA : ∀ j,adjointRatio (A j) (r j))
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>A j x+w j))
    {a β : ℝ} (ha : 0<a) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ j,a≤r j) (hHi : ∀ j,r j≤β)
    {Q : ℝ≥0} (hQ : 0<Q) {Qd : ℝ} (hQd : 0≤Qd)
    (hSupp : ∀ᵐ x ∂ν,‖x‖≤(Q:ℝ)) (hdν : ∀ᵐ x ∂differenceLaw ν,‖x‖≤Qd)
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0)
    (hSpan : Submodule.span ℝ ν.support=⊤)
    (hDiff : Submodule.span ℝ ((fun z : V×V=>z.1-z.2) '' (ν.support×ˢν.support))=⊤)
    (hStrict : ∀ z : V,z≠0 → ‖fourier ν z‖<1)
    (χ : 𝓢(W,ℂ)) (hχ : ∀ u,‖u‖≤1 → χ u=1) (hχ₁ : ∀ u,‖χ u‖≤1)
    (hχ₀ : ∀ u,2≤‖u‖ → χ u=0)
    (B : I→V→L[ℝ] W) {b : ℕ} (hb : 0<b)
    (hB : ∀ y≠0,∃ G : Finset I,b≤G.card ∧ ∀ i∈G,(B i).adjoint y≠0)
    {t : ℝ} (ht : 0<t) (hpeak : peakHeight ν<t) (ht₁ : t<1) :
    ∃ C>0,∀ᶠ n : ℕ in atTop,∀ X : Family (V:=V) (I:=I) a (n+1),
      ∀ y : W,∀ s∈Ioc (0:ℝ) 1,
        (arrayLaw ν (array B X)).real (closedBall y s)≤
          C*s^((finrank ℝ W:ℝ)-C*t^(b*(n+1))) := by
  let d := finrank ℝ W
  let k := d+1
  have hd : 0<(d:ℝ) := Nat.cast_pos.mpr finrank_pos
  have hdk : d<k := Nat.lt_succ_self d
  have hBinj (y : W) (hy : y≠0) : ∃ i,(B i).adjoint y≠0 := by
    obtain ⟨G,hG,hG'⟩ := hB y hy
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (hb.trans_le hG)
    exact ⟨i,hG' i hi⟩
  have hQreal : 0<(Q:ℝ) := NNReal.coe_pos.mpr hQ
  obtain ⟨ρ,hρ,hρa,hρ₁,hρsmall⟩ := exists_barrier_contraction hdk ha
  obtain ⟨R,_hR,C,hC,U,hU,hSpatial⟩ := uniform_family_spatial_bounds ν p A w r hA hp hν
    ha hβ hβ₁ hLo hHi hρ hρ₁.le B hBinj Q hQ hSupp hCenter k hρsmall
  obtain ⟨D,hD,_E₁,_hE₁,_E₂,_hE₂,hFamily⟩ := family_uniform_energy B ha hBinj
  let t₀ := (max (peakHeight ν) 0+t)/2
  have hTop : max (peakHeight ν) 0<t := max_lt hpeak ht
  have ht₀ : 0<t₀ := by dsimp only [t₀]; positivity
  have hpt : peakHeight ν<t₀ := by
    dsimp only [t₀]
    linarith only [hTop,le_max_left (peakHeight ν) (0:ℝ)]
  have htt : t₀<t := by dsimp only [t₀]; linarith only [hTop]
  obtain ⟨K,hK,hDef⟩ := strong_window_defect_uniform ν χ hχ hχ₀ k
    (fun i=>(B i).adjoint) hb hB hQreal.le hD.le ha hρ hρ₁.le hSupp ht₀ hpt htt ht₁.le
  have hK₀ : 0<K := zero_lt_one.trans_le hK
  have hθCenter (v : V) : (∫ x,phaseArg v x ∂ν)=0 := by
    unfold phaseArg
    simp_rw [real_inner_comm v _]
    rw [integral_const_mul,hCenter,mul_zero]
  obtain ⟨c,hc,M,hM,hCentral⟩ := family_central_and_global ν B ha hBinj hSpan hDiff hStrict
    hQreal hQd hK₀ hSupp hdν hθCenter χ hχ hχ₁ hχ₀ R
  let κ := ((1+4*C)/c)/(-Real.log ρ)
  have hκ : 0<κ := div_pos (by positivity) (neg_pos.mpr (Real.log_neg hρ hρ₁))
  let P := U*(1+2*((1+4*C)/c)*(M+4))*(ρ⁻¹)^(d:ℝ)
  let C' := max P κ
  have hC' : 0<C' := hκ.trans_le (le_max_right _ _)
  let e (n : ℕ) := t^(b*(n+1))
  have hε : Tendsto e atTop (𝓝 0) := by
    have hN : Tendsto (fun n : ℕ=>n+1) atTop atTop :=
      tendsto_atTop_mono (fun n : ℕ=>Nat.le_succ n) tendsto_id
    simpa only [e,pow_mul,Function.comp_apply] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg ht.le b)
        (pow_lt_one₀ ht.le ht₁ hb.ne')).comp hN
  have hSmall : ∀ᶠ n in atTop,κ*e n<(d:ℝ) := by
    have H := hε.const_mul κ
    rw [mul_zero] at H
    exact H.eventually_lt_const hd
  have hN : Tendsto (fun n : ℕ=>n+1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ=>Nat.le_succ n) tendsto_id
  refine ⟨C',hC',?_⟩
  filter_upwards [hCentral,hSmall,hN.eventually hDef] with n hnC hnS hnD
  let m := n+1
  let sK := K*Real.sqrt (m:ℝ)
  have hm : 0<m := Nat.succ_pos n
  have hmR : 1≤(m:ℝ) := by exact_mod_cast Nat.one_le_of_lt hm
  have hsK : 1≤sK := one_le_mul_of_one_le_of_one_le hK (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hmR)
  have hOp (X : Family (V:=V) (I:=I) a m) (i : index (I:=I) m) : ‖array B X i‖≤D :=
    ((hFamily m hm X).1 i).trans
      ((div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm))).mpr
        (le_mul_of_one_le_right hD.le (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hmR)))
  obtain ⟨N,Knext,hNext,hSpace⟩ := hSpatial n
  have hχI : Integrable (dilatedCutoff χ sK) :=
    χ.integrable.comp_smul (inv_ne_zero (zero_lt_one.trans_le hsK).ne')
  obtain ⟨U',hU',hBoth⟩ := actual_band_weighted_bound (I:=index (I:=I) m)
    ν hQreal.le hD.le hsK hSupp χ hχ₀ k
  have hLower (X : Family (V:=V) (I:=I) a m) (y : W) :
      -U'*weight k y≤(band (dilatedCutoff χ sK) (arrayLaw ν (array B X)) y).re := by
    have hh : ‖band (dilatedCutoff χ sK) (arrayLaw ν (array B X)) y‖≤U'*weight k y := by
      unfold weight
      rw [←div_eq_mul_inv]
      exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hBoth (array B X) (hOp X) y)
    rw [neg_mul]
    exact (neg_le_neg hh).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  have he : 0≤e n := pow_nonneg ht.le _
  have he₁ : e n≤1 := pow_le_one₀ ht.le ht₁.le
  have hα : 0≤(d:ℝ)-κ*e n := sub_nonneg.mpr hnS.le
  have hCen (X : Family (V:=V) (I:=I) a m) (y : W) :
      ‖band (dilatedCutoff χ sK) (arrayLaw ν (array B X)) y‖≤M ∧
      (‖y‖≤R → c≤(band (dilatedCutoff χ sK) (arrayLaw ν (array B X)) y).re) := by
    simpa only [sK,m,Nat.cast_succ] using hnC X y
  have hActual := prefix_small_ball_from_actual_window ν p A w r hp hν (array B)
    (fun X i=>(X i).scale) N k hρ hρ₁ Knext hNext (dilatedCutoff χ sK) hχI
    he he₁ hU.le hC.le hc hM.le
    (fun X y=>(hSpace X y).1)
    (fun X y=>(Complex.re_le_norm _).trans (hCen X y).1)
    ⟨U',hU',hLower⟩ (fun X y=>(hCen X y).2)
    (fun X=>hnD (array B X) (hOp X) (family_strong_ratio B X))
    (fun X y=>(hSpace X y).2.1) (fun X y=>(hSpace X y).2.2) hα
  intro X y s hs
  refine (hActual s hs X y).trans ?_
  have hExp : (d:ℝ)-C'*e n≤(d:ℝ)-κ*e n := by
    linarith only [mul_le_mul_of_nonneg_right (le_max_right P κ) he]
  have hRpow := Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hExp
  exact mul_le_mul (le_max_left _ _) hRpow (Real.rpow_nonneg hs.1.le _) hC'.le

#print axioms concrete_array_small_ball_cap
end PeakFlat.ConcreteArraySmallBallCap
