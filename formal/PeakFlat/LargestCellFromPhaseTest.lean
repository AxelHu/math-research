import PeakFlat.ActualRieszCells
import PeakFlat.MeshInfinityDimensions

/-! The paper's genuinely occupied largest-cell bound follows from
the positive phase-test integral at each initial run of centers.
All frequency-count, low-pass and logarithmic scale steps are explicit. -/
noncomputable section
namespace PeakFlat.LargestCellFromPhaseTest
open Real Set Finset MeasureTheory Measure Metric Module Filter Topology
open PeakFlat.MeshMaxMass PeakFlat.MeshInfinityDimensions PeakFlat.EuclideanGrid
  PeakFlat.PhaseTestTail PeakFlat.ActualRieszCells PeakFlat.FrequentPeaks
open scoped NNReal ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem infinity_entropy_from_lacunary_phase_tests (ν : Measure V) [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0≤R) (hB : ∀ᵐ x ∂ν,‖x‖≤R) (ξ : ℕ→V) (w : ℕ→ℂ)
    (hw : ∀ j,‖w j‖=1) (hL : ∀ j,4*‖ξ j‖≤‖ξ (j+1)‖) (hFirst : 4≤‖ξ 0‖)
    {Q b : ℝ} (hQ : 1<Q) (hU : ∀ j,‖ξ (j+1)‖≤Q*‖ξ j‖)
    (hb : 0<b)
    (hMoment : ∀ n : ℕ,(1+b/4)^n≤∫ x,phaseTest (phaseMode ξ (fun j : Fin n=>w j)) (1/2) x ∂ν) :
    ∃ C : ℝ,∀ᶠ r : ℝ in 𝓝[>] 0,
      meshInfinityEntropy ν r≤((finrank ℝ V:ℝ)-Real.log (1+b/4)/Real.log Q)*Real.log r⁻¹+C := by
  have hf : 0<‖ξ 0‖ := (by norm_num : (0:ℝ)<4).trans_le hFirst
  have hg : 0<1+b/4 := by positivity
  have hg₁ : 1<1+b/4 := by linarith only [hb]
  have hG : 0<Real.log (1+b/4) := Real.log_pos hg₁
  have hQ' : 0<Real.log Q := Real.log_pos hQ
  obtain ⟨c,hc,D,H⟩ := actual_occupied_phase_test ν hR hB
  let K := Real.log (1+b/4)/Real.log Q
  refine ⟨2*D-Real.log c+K*Real.log ‖ξ 0‖,?_⟩
  have hCut : ∀ᶠ r : ℝ in 𝓝[>] 0,r<min 1 ‖ξ 0‖⁻¹ :=
    (gt_mem_nhds (lt_min zero_lt_one (inv_pos.mpr hf))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hCut,(show ∀ᶠ r : ℝ in 𝓝[>] 0,0<r from self_mem_nhdsWithin)] with r hr hr₀
  have hr₁ : r≤1 := hr.le.trans (min_le_left _ _)
  have hCut' : ‖ξ 0‖≤r⁻¹ := by
    have HH := (inv_anti₀ hr₀ (hr.le.trans (min_le_right _ _)))
    rwa [inv_inv] at HH
  obtain ⟨n,hN,hFreq⟩ := many_peaks_below_cutoff ξ hQ hf hCut' hU
  have hTest := (H ξ (fun j : Fin n=>w j) (1/2) (fun j=>hw j)
    (by norm_num) le_rfl hL hFirst hr₀ hr₁ hFreq).1
  have hM := (mul_le_mul_of_nonneg_left (hMoment n) ((mul_pos hc (pow_pos hr₀ _)).le)).trans hTest
  have hMax : 0<maxMass ν r :=
    pos_of_mul_pos_right ((mul_pos (mul_pos hc (pow_pos hr₀ _)) (pow_pos hg _)).trans_le hM)
      (Real.exp_pos _).le
  have hLog := Real.log_le_log (mul_pos (mul_pos hc (pow_pos hr₀ _)) (pow_pos hg _)) hM
  rw [Real.log_mul (mul_pos hc (pow_pos hr₀ _)).ne' (pow_pos hg _).ne',
    Real.log_mul hc.ne' (pow_pos hr₀ _).ne',Real.log_mul (Real.exp_pos _).ne' hMax.ne',
    Real.log_exp,Real.log_pow,Real.log_pow] at hLog
  have hN' := mul_le_mul_of_nonneg_right hN hG.le
  rw [Real.log_div (inv_pos.mpr hr₀).ne' hf.ne'] at hN'
  have hEq : (Real.log r⁻¹-Real.log ‖ξ 0‖)/Real.log Q*Real.log (1+b/4)=
      K*Real.log r⁻¹-K*Real.log ‖ξ 0‖ := by
    unfold K
    ring
  rw [hEq] at hN'
  rw [Real.log_inv] at hN'
  rw [meshInfinityEntropy,Real.log_inv]
  nlinarith only [hLog,hN']

theorem infinity_dimension_from_lacunary_phase_tests (ν : Measure V) [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0≤R) (hB : ∀ᵐ x ∂ν,‖x‖≤R) (ξ : ℕ→V) (w : ℕ→ℂ)
    (hw : ∀ j,‖w j‖=1) (hL : ∀ j,4*‖ξ j‖≤‖ξ (j+1)‖) (hFirst : 4≤‖ξ 0‖)
    {Q b : ℝ} (hQ : 1<Q) (hU : ∀ j,‖ξ (j+1)‖≤Q*‖ξ j‖)
    (hb : 0<b)
    (hMoment : ∀ n : ℕ,(1+b/4)^n≤∫ x,phaseTest (phaseMode ξ (fun j : Fin n=>w j)) (1/2) x ∂ν) :
    upperInfinityDim ν≤(finrank ℝ V:ℝ)-Real.log (1+b/4)/Real.log Q := by
  obtain ⟨C,hC⟩ := infinity_entropy_from_lacunary_phase_tests ν hR hB ξ w hw hL hFirst hQ hU hb hMoment
  have hLo : ∀ᶠ r : ℝ in 𝓝[>] 0,(0:ℝ)*Real.log r⁻¹-0≤meshInfinityEntropy ν r :=
    Eventually.of_forall (fun r=>by
      rw [zero_mul,sub_zero,meshInfinityEntropy]
      exact neg_nonneg.mpr (Real.log_nonpos
        (measureReal_nonneg.trans (mass_le_max_mass ν r (fun _=>0))) (max_mass_le_one ν r)))
  exact (infinity_dim_bounds_from_entropy ν hC hLo).2.2

#print axioms infinity_dimension_from_lacunary_phase_tests
end PeakFlat.LargestCellFromPhaseTest
