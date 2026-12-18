import PeakFlat.RadiusCover
import PeakFlat.NormalizedLowerSpectrum

/-! The real unit-cover count of the genuine strict spectrum obeys
the moment bound with one extra \(d\delta\) in its exponent. -/
noncomputable section
namespace PeakFlat.CoverFourierPower
open MeasureTheory Measure Filter Metric Set Topology Module
open PeakFlat.ActualFourierLaw PeakFlat.ActualMoment PeakFlat.RadiusCover
  PeakFlat.ActualSpectrumPackingLower
open scoped ENNReal NNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

omit [Nontrivial V] in
private theorem strict_level_moment (ν : Measure V) [IsProbabilityMeasure ν] (T a : ℝ)
    (ha : 0≤a) (m : ℕ) :
    let S := closedBall (0:V) T ∩ {x|a<‖fourier ν x‖}
    a^(2*m)*volume.real S≤∫ x in closedBall (0:V) T,‖fourier ν x‖^(2*m) := by
  dsimp only
  let S := closedBall (0:V) T ∩ {x|a<‖fourier ν x‖}
  let f (x : V) := ‖fourier ν x‖^(2*m)
  have hS : MeasurableSet S := measurableSet_closedBall.inter
    (measurableSet_lt measurable_const (fourier_continuous ν).norm.measurable)
  haveI : IsFiniteMeasure (volume.restrict (closedBall (0:V) T)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall (0:V) T).measure_lt_top⟩
  have hF : IntegrableOn f (closedBall (0:V) T) := by
    apply (integrable_const (1:ℝ)).mono'
    · exact ((fourier_continuous ν).norm.pow _).aestronglyMeasurable
    · exact ae_of_all _ (fun x=>by
        change ‖‖fourier ν x‖^(2*m)‖≤1
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact pow_le_one₀ (norm_nonneg _) (fourier_norm_le_one _ _))
  have hSub : S⊆closedBall (0:V) T := inter_subset_left
  haveI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_of_le _ (Measure.restrict_mono hSub le_rfl)
  have hPoint (x : V) (hx : x∈S) : a^(2*m)≤f x :=
    pow_le_pow_left₀ ha hx.2.le _
  change a^(2*m)*volume.real S≤_
  calc
    _ = ∫ x in S,a^(2*m) := by rw [setIntegral_const,smul_eq_mul,mul_comm]
    _ ≤ ∫ x in S,f x :=
      setIntegral_mono_on (integrable_const _) (hF.mono_set hSub) hS hPoint
    _ ≤ ∫ x in closedBall (0:V) T,f x :=
      setIntegral_mono_set hF (ae_of_all _ (fun _=>pow_nonneg (norm_nonneg _) _)) (ae_of_all _ hSub)

theorem count_power_from_moment (ν : Measure V) [IsProbabilityMeasure ν]
    (L : ℝ≥0) (hL : LipschitzWith L (fourier ν)) (m : ℕ) {A η δ : ℝ}
    (hA : 0≤A) (hδ : 0<δ)
    (hMom : ∀ T≥1,(∫ ξ in closedBall (0:V) T,‖fourier ν ξ‖^(2*m))≤A*T^η) :
    ∃ B≥0,∀ T≥1,(unitCoverCount (actualSpectrum ν δ T):ℝ)
      ≤ B*T^(η+(2*(m:ℝ)+finrank ℝ V)*δ) := by
  let C := (2:ℝ)*(L+1)
  have hC : 0<C := by dsimp [C]; positivity
  let W := volume.real (ball (0:V) 1)
  have hW : 0<W := ENNReal.toReal_pos (measure_ball_pos volume (0:V) zero_lt_one).ne'
    ((measure_mono ball_subset_closedBall).trans_lt ((isCompact_closedBall (0:V) (1:ℝ)).measure_lt_top)).ne
  let d := finrank ℝ V
  let K : ℝ := W / C^d / (2:ℝ)^(2*m)
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨A*2^η/K,by positivity,?_⟩
  intro T hT
  have hT₀ := zero_lt_one.trans_le hT
  let a := T^(-δ)
  have ha : 0<a := Real.rpow_pos_of_pos hT₀ _
  have ha₁ : a≤1 := Real.rpow_le_one_of_one_le_of_nonpos hT (neg_nonpos.mpr hδ.le)
  let r := a/C
  have hr : 0<r := div_pos ha hC
  have hr₁ : r≤1/2 := by
    apply (div_le_iff₀ hC).2
    have h : 1≤(1/2:ℝ)*C := by dsimp [C]; linarith [L.coe_nonneg]
    exact ha₁.trans h
  have hErr : (L:ℝ)*r≤a/2 := by
    calc
      _ ≤ (L+1:ℝ)*r := mul_le_mul_of_nonneg_right (by linarith) hr.le
      _ = _ := by dsimp [r,C]; field_simp
  let S := actualSpectrum ν δ T
  let U := closedBall (0:V) (2*T) ∩ {x|a/2<‖fourier ν x‖}
  have hS : Bornology.IsBounded S := (isBounded_closedBall : Bornology.IsBounded (closedBall (0:V) T)).subset inter_subset_left
  have hU : volume U≠⊤ := ((measure_mono inter_subset_left).trans_lt
    ((isCompact_closedBall (0:V) (2*T)).measure_lt_top)).ne
  have hBall (x : V) (hx : x∈S) : ball x r⊆U := by
    intro y hy
    have hxT := mem_closedBall_zero_iff.mp hx.1
    have hxy := mem_ball.mp hy
    have hD := dist_triangle y x 0
    rw [dist_zero_right,dist_zero_right] at hD
    have hf := hL.dist_le_mul x y
    rw [dist_eq_norm,dist_comm x y] at hf
    have hf' : ‖fourier ν x‖≤‖fourier ν y‖+(L:ℝ)*r := by
      have hTri := (norm_add_le (fourier ν x-fourier ν y) (fourier ν y))
      rw [sub_add_cancel] at hTri
      linarith only [hTri,hf,mul_le_mul_of_nonneg_left hxy.le L.coe_nonneg]
    refine ⟨mem_closedBall_zero_iff.mpr (by linarith only [hxT,hxy,hD,hr₁,hT]),?_⟩
    have hxa : a<‖fourier ν x‖ := hx.2
    change a/2<‖fourier ν y‖
    linarith only [hxa,hf',hErr]
  have hVol := unitCover_le_volume_of_thickening hS hU hr₁ hBall
  rw [volume_ball_real_scale r hr.le] at hVol
  have hInt := strict_level_moment ν (2*T) (a/2) (by positivity) m
  have hBound := (mul_le_mul_of_nonneg_left hVol (pow_nonneg (by positivity : 0≤a/2) (2*m))).trans hInt
  have hTotal := hBound.trans (hMom (2*T) (by linarith))
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hT₀.le] at hTotal
  have hFact : (a/2)^(2*m)*((unitCoverCount S:ℝ)*(r^d*W)) =
      (unitCoverCount S:ℝ)*(K*T^(-((2*(m:ℝ)+(d:ℝ))*δ))) := by
    dsimp [K,r,a]
    rw [div_pow,div_pow,←Real.rpow_natCast (T^(-δ)) (2*m),
      ←Real.rpow_natCast (T^(-δ)) d,←Real.rpow_mul hT₀.le,←Real.rpow_mul hT₀.le]
    rw [show -((2*(m:ℝ)+(d:ℝ))*δ)=(-δ)*(↑(2*m):ℝ)+(-δ)*(d:ℝ) by push_cast; ring,
      Real.rpow_add hT₀]
    ring
  have hH : (unitCoverCount S:ℝ)*(K*T^(-((2*(m:ℝ)+(d:ℝ))*δ))) ≤ A*(2^η*T^η) := by
    change (a/2)^(2*m)*((unitCoverCount S:ℝ)*(r^d*W)) ≤ _ at hTotal
    rwa [hFact] at hTotal
  have hDiv := (le_div_iff₀ (mul_pos hK (Real.rpow_pos_of_pos hT₀ _))).2 hH
  refine hDiv.trans_eq ?_
  let e := (2*(m:ℝ)+(d:ℝ))*δ
  change A*(2^η*T^η)/(K*T^(-e)) = (A*2^η/K)*T^(η+e)
  rw [Real.rpow_neg hT₀.le,div_mul_eq_div_div,div_inv_eq_mul,Real.rpow_add hT₀]
  ring

#print axioms count_power_from_moment
end PeakFlat.CoverFourierPower
