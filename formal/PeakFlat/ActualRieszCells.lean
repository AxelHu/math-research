import PeakFlat.PhaseTestCellBridge
import PeakFlat.LogarithmicEntropyDeficit
import PeakFlat.LowPassProbability

/-! The low-pass witness normalizes the genuine Riesz test. The
lacunary frequency sum controls its logarithmic oscillation on every
actual mesh cell by one constant, independent of the mesh or modes. -/
noncomputable section
namespace PeakFlat.ActualRieszCells
open Real Set Finset MeasureTheory Measure Metric Module
open PeakFlat.EntropyCellCounting PeakFlat.MeshMaxMass PeakFlat.EuclideanGrid
  PeakFlat.PhaseTestTail PeakFlat.PhaseTestCellBridge PeakFlat.LowPassSchwartz
  PeakFlat.LowPassProbability PeakFlat.EuclideanCellEntropy PeakFlat.LogarithmicEntropyDeficit
  PeakFlat.FourierCellEntropy
open scoped NNReal ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def phaseMode {n : ℕ} (ξ : ℕ→V) (w : Fin n→ℂ) (j : Fin n) (x : V) : ℝ :=
  (w j*phase (ξ j) x).re

omit [FiniteDimensional ℝ V] [BorelSpace V] [MeasurableSpace V] in
theorem phaseMode_abs {n : ℕ} (ξ : ℕ→V) (w : Fin n→ℂ) (hw : ∀ j,‖w j‖=1) (j : Fin n) (x : V) :
    |phaseMode ξ w j x|≤1 := by
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_mul,hw,phase_norm,mul_one]

omit [FiniteDimensional ℝ V] in
theorem phaseMode_measurable {n : ℕ} (ξ : ℕ→V) (w : Fin n→ℂ) (j : Fin n) :
    Measurable (phaseMode ξ w j) :=
  Complex.continuous_re.measurable.comp (measurable_const.mul (phase_measurable _))

theorem actual_occupied_phase_test (ν : Measure V) [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0≤R) (hB : ∀ᵐ x ∂ν,‖x‖≤R) :
    ∃ c>0,∃ D : ℝ,∀ {n : ℕ} (ξ : ℕ→V) (w : Fin n→ℂ) (α : ℝ),
      (∀ j,‖w j‖=1) → 0≤α → α≤1/2 →
      (∀ j,4*‖ξ j‖≤‖ξ (j+1)‖) → 4≤‖ξ 0‖ →
      ∀ {r : ℝ},0<r → r≤1 → (∀ j<n,‖ξ j‖≤r⁻¹) →
      let F := phaseTest (phaseMode ξ w) α
      c*r^finrank ℝ V*(∫ x,F x ∂ν)≤Real.exp (2*D)*maxMass ν r ∧
      ∀ T : ℝ,∀ A : Finset (Addr V),A⊆occupied ν R r →
        (∀ z∈A,∃ x∈mesh r z,Real.exp T≤F x) →
        (A.card:ℝ)*(c*r^finrank ℝ V)≤Real.exp (2*D-T) := by
  let R' := R+2*distConstant V
  have hR' : 0≤R' := by linarith only [hR,distConstant_pos V]
  obtain ⟨μ,hμ,hBand,c,hc,hMass⟩ := exists_lowPass_probability (V:=V) R' hR'
  letI : IsProbabilityMeasure μ := hμ
  refine ⟨c,hc,4*Real.pi*(4/3:ℝ)*distConstant V,?_⟩
  intro n ξ w α hw hα hα₁ hL hFirst r hr hr₁ hCut F
  let D := 4*Real.pi*(4/3:ℝ)*distConstant V
  have hUnit := phaseMode_abs ξ w hw
  have hMeas := phaseMode_measurable ξ w
  have hα' : |α|≤1/2 := by rwa [abs_of_nonneg hα]
  have hA : 0<c*r^finrank ℝ V := mul_pos hc (pow_pos hr _)
  have hM (z : Addr V) (hz : z∈occupied ν R r) : c*r^finrank ℝ V≤μ.real (mesh r z) := by
    rw [←mesh_volume hr]
    exact hMass _ (occupied_cell_local ν hr hr₁ hB hz) (mesh_measurable r z)
  have hLip (j : Fin n) (x y : V) :
      |phaseMode ξ w j x-phaseMode ξ w j y|≤(4*Real.pi*‖ξ j‖)*dist x y := by
    unfold phaseMode
    rw [←Complex.sub_re,←mul_sub]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,hw,one_mul]
    exact phase_spatial_lipschitz (ξ j) x y
  have hOsc (z : Addr V) (_hz : z∈occupied ν R r) (x : V) (hx : x∈mesh r z) :
      |Real.log (F x)-Real.log (F (corner r z))|≤D := by
    have H := log_barrier_oscillation (Finset.univ : Finset (Fin n)) (phaseMode ξ w)
      (fun j=>4*Real.pi*‖ξ j‖) (fun j _=>hUnit j) (fun j _=>hLip j) hα hα₁ x (corner r z)
    have hSum := cutoff_lacunary_sum ξ hL n (inv_nonneg.mpr hr.le) hCut
    rw [←Finset.mul_sum] at H
    have hX := mesh_distance hr z x hx
    have h₁ : 2*α≤1 := by linarith only [hα₁]
    have h₂ := mul_le_mul_of_nonneg_right h₁
      (show 0≤(4*Real.pi*(∑ j : Fin n,‖ξ j‖))*dist x (corner r z) by positivity)
    have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul hSum hX dist_nonneg (by positivity))
      (show 0≤4*Real.pi by positivity)
    have h₄ : (4*Real.pi)*((4/3:ℝ)*r⁻¹*(distConstant V*r))=D := by
      unfold D
      field_simp
    change |Real.log (∏ j,(1+α*phaseMode ξ w j x))-
      Real.log (∏ j,(1+α*phaseMode ξ w j (corner r z)))|≤D
    rw [dist_comm x (corner r z)] at H h₂
    nlinarith only [H,h₂,h₃,h₄]
  have hNorm : (∫ x,F x ∂μ)=1 :=
    realRiesz_integral_one μ ξ hL hFirst phase phase_measurable phase_norm phase_zero phase_add phase_neg hBand w α
  have hI : Integrable F ν := phaseTest_integrable ν _ hUnit hMeas hα'
  have hJ : Integrable F μ := phaseTest_integrable μ _ hUnit hMeas hα'
  have hPos : ∀ x,0<F x := phaseTest_pos _ hUnit hα'
  exact ⟨max_mass_from_true_phase_test ν μ hr hB F hI hJ hPos hA hM hOsc hNorm,
    fun T A hA0 hGood=>good_cell_card_from_phase_test ν μ hr F hJ hPos hA hM hOsc hNorm A hA0 hGood⟩

#print axioms actual_occupied_phase_test
end PeakFlat.ActualRieszCells
