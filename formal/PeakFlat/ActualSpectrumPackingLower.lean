import PeakFlat.Packing
import PeakFlat.ActualMoment

/-! The subset-sum packing implies a real-volume lower bound for the
paper's genuine 2π-normalized, strict-threshold spectrum. -/
noncomputable section
namespace PeakFlat.ActualSpectrumPackingLower
open MeasureTheory Measure Filter Metric Set Topology Module
open PeakFlat.ActualFourierLaw PeakFlat.ActualMoment PeakFlat.Packing
open scoped ENNReal NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

omit [FiniteDimensional ℝ V] [Nontrivial V] in
theorem fourier_lipschitz_of_bounded (ν : Measure V) [IsProbabilityMeasure ν] (R : ℝ≥0)
    (hR : ∀ᵐ x ∂ν,‖x‖≤R) : ∃ L : ℝ≥0,LipschitzWith L (fourier ν) := by
  let Q : ℝ≥0 := ⟨2*Real.pi,by positivity⟩
  have H : LipschitzWith Q (fun x:V=>(2*Real.pi) • x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0≤2*Real.pi)]
    exact le_rfl
  exact ⟨(2*R)*Q,(compact_charFun_lipschitz ν R hR).comp H⟩

theorem volume_ball_real_scale (r : ℝ) (hr : 0≤r) :
    (volume : Measure V).real (ball 0 r)
      = r^(finrank ℝ V)*(volume : Measure V).real (ball 0 1) := by
  unfold Measure.real
  rw [InnerProductSpace.volume_ball,InnerProductSpace.volume_ball]
  simp only [ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]

theorem actual_spectrum_packing (ν : Measure V) (L : ℝ≥0) (hL : LipschitzWith L (fourier ν))
    (ξ : ℕ→V) (hξ : ∀ i,4*‖ξ i‖≤‖ξ (i+1)‖) (h0 : 4≤‖ξ 0‖) :
    ∃ C>0,∀ (T δ : ℝ) (n k : ℕ),1≤T → T^(-δ)≤1/4 → ‖ξ n‖≤T/3 →
      (∀ s∈Finset.powersetCard k (Finset.range (n+1)),4*T^(-δ)≤‖fourier ν (position ξ s)‖) →
      C*T^(-(finrank ℝ V:ℝ)*δ)*((n+1).choose k:ℝ)≤volume.real (actualSpectrum ν δ T) := by
  let A := (volume : Measure V).real (ball 0 1)
  have hA : 0<A := ENNReal.toReal_pos (measure_ball_pos volume (0:V) zero_lt_one).ne'
    ((measure_mono ball_subset_closedBall).trans_lt ((isCompact_closedBall (0:V) (1:ℝ)).measure_lt_top)).ne
  let E := (2:ℝ)/((L:ℝ)+1)
  have hL₁ : 0<(L:ℝ)+1 := by positivity
  have hE : 0<E := div_pos (by norm_num) hL₁
  let C := E^(finrank ℝ V)*A
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro T δ n k hT hSmall hR hP
  have hT₀ := zero_lt_one.trans_le hT
  let ρ := 2*T^(-δ)
  let r := ρ/((L:ℝ)+1)
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hr : 0<r := div_pos hρ hL₁
  have hB : r≤ρ := div_le_self hρ.le (by linarith [L.coe_nonneg])
  have hr₁ : r≤1/2 := hB.trans (by dsimp [ρ]; linarith [hSmall])
  have hl : (L:ℝ)*r≤ρ := by
    rw [show (L:ℝ)*r=ρ*((L:ℝ)/((L:ℝ)+1)) by dsimp [r]; ring]
    exact mul_le_of_le_one_right hρ.le ((div_le_one hL₁).mpr (le_add_of_nonneg_right zero_le_one))
  have hSub : {x : V | ‖x‖≤T ∧ ρ≤‖fourier ν x‖} ⊆ actualSpectrum ν δ T := by
    intro x hx
    refine ⟨mem_closedBall_zero_iff.mpr hx.1, ?_⟩
    have hP' : 0<T^(-δ) := Real.rpow_pos_of_pos hT₀ _
    exact (show T^(-δ)<ρ from by dsimp [ρ]; linarith).trans_le hx.2
  have H := (spectral_volume_lower ξ hξ h0 n k T ρ r hr hr₁
    (hr₁.trans (by linarith)) hR (fourier ν) L hL hl
    (fun s hs => by dsimp [ρ]; rw [←mul_assoc,show (2:ℝ)*2=4 by norm_num]; exact hP s hs)).trans
    (measure_mono hSub)
  have hFin : (volume : Measure V) (actualSpectrum ν δ T)≠⊤ :=
    ((measure_mono (inter_subset_left : actualSpectrum ν δ T⊆closedBall (0:V) T)).trans_lt
      ((isCompact_closedBall (0:V) T).measure_lt_top)).ne
  have H' := ENNReal.toReal_mono hFin H
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,←Measure.real_def,
    volume_ball_real_scale (V:=V) r hr.le] at H'
  change _≤volume.real (actualSpectrum ν δ T) at H'
  have hEq : r=E*T^(-δ) := by dsimp [r,E,ρ]; ring
  rw [hEq,mul_pow,←Real.rpow_natCast (T^(-δ)),←Real.rpow_mul hT₀.le,
    show (-δ)*(finrank ℝ V:ℝ)=-(finrank ℝ V:ℝ)*δ by ring] at H'
  convert H' using 1
  dsimp [C,A]
  ring

#print axioms actual_spectrum_packing
end PeakFlat.ActualSpectrumPackingLower
