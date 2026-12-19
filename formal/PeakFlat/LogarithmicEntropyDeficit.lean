import PeakFlat.ActualCellPhase
import PeakFlat.FrequentPeaks
import Mathlib.Tactic

/-! The finite-grid Shannon deficit on the actual rounded measure.
A uniformly lacunary peak supply gives a positive log-scale
entropy deficit with no assumed low-pass normalizer. -/
noncomputable section
namespace PeakFlat.LogarithmicEntropyDeficit
open MeasureTheory Measure Set Metric Finset Real
open EntropyBarrier Packing FrequentPeaks LowPassSchwartz EuclideanCellEntropy ActualCellPhase

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {I : Type*}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem cutoff_lacunary_sum (ξ : ℕ→V) (hL : ∀ j,4*‖ξ j‖≤‖ξ (j+1)‖)
    (n : ℕ) {U : ℝ} (hU : 0≤U) (hN : ∀ j<n,‖ξ j‖≤U) :
    ∑ j : Fin n,‖ξ j‖≤(4/3:ℝ)*U := by
  rw [Fin.sum_univ_eq_sum_range (fun j=>‖ξ j‖)]
  cases n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    exact mul_nonneg (by norm_num) hU
  | succ n =>
    rw [Finset.sum_range_succ]
    have H := sum_prior_norm ξ hL n
    have H' := hN n (Nat.lt_succ_self n)
    linarith only [H,H']

theorem true_measure_logarithmic_deficit (ν : Measure V) [IsProbabilityMeasure ν]
    (R : ℝ) (hR : 0≤R) (vConst dConst : ℝ) (hvConst : 0<vConst) (hdConst : 0<dConst) (ξ : ℕ→V)
    (hL : ∀ j,4*‖ξ j‖≤‖ξ (j+1)‖) (hfirst : 4≤‖ξ 0‖)
    {Q γ : ℝ} (hQ : 1<Q) (hUpper : ∀ j,‖ξ (j+1)‖≤Q*‖ξ j‖)
    (hγ : 0<γ) (hγ' : γ≤1) (hPeak : ∀ j,γ≤‖∫ x,phase (ξ j) x ∂ν‖) :
    ∃ C : ℝ,∀ (B : Finset I) (cell : I→Set V) (center : I→V) {r : ℝ},
      0<r → ‖ξ 0‖≤γ/(8*π*dConst*r) →
      (∀ i∈B,0<ν.real (cell i)) → (∑ i∈B,ν.real (cell i)=1) →
      (∀ i∈B,MeasurableSet (cell i)) →
      Set.Pairwise (↑B : Set I) (fun i j=>Disjoint (cell i) (cell j)) →
      (∀ᵐ x ∂ν,∃ i∈B,x∈cell i) →
      (∀ i∈B,cell i⊆closedBall (0:V) R) →
      (∀ i∈B,vConst*r^Module.finrank ℝ V≤volume.real (cell i)) →
      (∀ i∈B,∀ x∈cell i,dist (center i) x≤dConst*r) →
      entropy B (fun i=>ν.real (cell i))≤
        ((Module.finrank ℝ V:ℝ)-γ^2/(16*log Q))*log r⁻¹+C := by
  obtain ⟨C,hC⟩ := uniform_euclidean_cell_entropy (V:=V) (I:=I) R hR vConst dConst hvConst
  have hn0 : 0<‖ξ 0‖ := (by norm_num : (0:ℝ)<4).trans_le hfirst
  have hQ' := log_pos hQ
  let A := γ/(8*π*dConst)
  have hA : 0<A := div_pos hγ (by positivity)
  refine ⟨C+γ^2/3-(γ^2/(16*log Q))*(log A-log ‖ξ 0‖),
    fun B cell center r hr hcut hp hm hMeas hDisj hCover hCell hVol hDist=>?_⟩
  let U := γ/(8*π*dConst*r)
  have hU : 0<U := hn0.trans_le hcut
  obtain ⟨n,hN,hFreq⟩ := many_peaks_below_cutoff ξ hQ hn0 hcut hUpper
  have hRounded (j : Fin n) : γ/2≤‖∑ i∈B,(ν.real (cell i):ℂ)*phase (ξ j) (center i)‖ :=
    rounded_cells_peak ν B cell center hMeas hDisj hCover (mul_pos hdConst hr) (ξ j) hDist
      (by simpa only [mul_assoc] using hFreq j j.isLt) (hPeak j)
  have H := hC B (fun i=>ν.real (cell i)) cell center ξ hr hγ.le hγ' hL hfirst hp hm hMeas
    hDisj hCell hVol hDist hRounded
  have hS := cutoff_lacunary_sum ξ hL n hU.le hFreq
  have hS' : (γ/2)*(4*π*dConst*r*(∑ j : Fin n,‖ξ j‖))≤γ^2/3 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS (by positivity))
      (by positivity)).trans_eq ?_
    change (γ/2)*(4*π*dConst*r*((4/3:ℝ)*U))=γ^2/3
    unfold U
    field_simp [pi_pos.ne',hdConst.ne',hr.ne']
    ring
  have hN' : γ^2/(16*log Q)*(log r⁻¹+(log A-log ‖ξ 0‖))≤(n:ℝ)*γ^2/16 := by
    have e : log (U/‖ξ 0‖)=log r⁻¹+(log A-log ‖ξ 0‖) := by
      rw [show U=A/r by unfold U A; field_simp [pi_pos.ne',hdConst.ne',hr.ne']]
      rw [log_div (div_pos hA hr).ne' hn0.ne',log_div hA.ne' hr.ne',log_inv]
      ring
    change log (U/‖ξ 0‖)/log Q≤(n:ℝ) at hN
    rw [e] at hN
    have H := mul_le_mul_of_nonneg_right hN (show 0≤γ^2/16 by positivity)
    have E : γ^2/(16*log Q)*(log r⁻¹+(log A-log ‖ξ 0‖))=
      ((log r⁻¹+(log A-log ‖ξ 0‖))/log Q)*(γ^2/16) := by
      field_simp [hQ'.ne']
    linarith only [H,E,show (n:ℝ)* (γ^2/16)=(n:ℝ)*γ^2/16 by ring]
  have HE : ((Module.finrank ℝ V:ℝ)-γ^2/(16*log Q))*log r⁻¹+
      (C+γ^2/3-(γ^2/(16*log Q))*(log A-log ‖ξ 0‖)) =
      (Module.finrank ℝ V:ℝ)*log r⁻¹+C+γ^2/3-
        (γ^2/(16*log Q))*(log r⁻¹+(log A-log ‖ξ 0‖)) := by ring
  rw [HE]
  linarith only [H,hS',hN']

#print axioms cutoff_lacunary_sum
#print axioms true_measure_logarithmic_deficit
end PeakFlat.LogarithmicEntropyDeficit
