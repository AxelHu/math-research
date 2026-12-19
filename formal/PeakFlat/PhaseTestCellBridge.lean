import PeakFlat.PhaseTestTail
import PeakFlat.MeshMaxMass
import PeakFlat.EuclideanCellEntropy

/-! A positive phase test of mass one under the low-pass comparison
probability supplies the weighted maximum-mass estimate and counts
the genuine cells which meet its large-value set. -/
noncomputable section
namespace PeakFlat.PhaseTestCellBridge
open Real Set Finset MeasureTheory Measure Metric Module
open PeakFlat.EntropyCellCounting PeakFlat.MeshMaxMass PeakFlat.EuclideanGrid
  PeakFlat.PhaseTestTail
open scoped NNReal ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem positive_test_from_occupied (ν : Measure V) [IsProbabilityMeasure ν]
    {R r : ℝ} (hr : 0<r) (hB : ∀ᵐ x ∂ν,‖x‖≤R) (F : V→ℝ)
    (hI : Integrable F ν) (hPos : ∀ x,0<F x) {D : ℝ}
    (hOsc : ∀ z∈occupied ν R r,∀ x∈mesh r z,Real.log (F x)-Real.log (F (corner r z))≤D) :
    (∫ x,F x ∂ν)≤Real.exp D*maxMass ν r*(∑ z∈occupied ν R r,F (corner r z)) := by
  let B := occupied ν R r
  have hCover : (⋃ z∈B,mesh r z)=ᵐ[ν] Set.univ :=
    (occupied_cover ν hr hB).mono (fun x hx=>by
      apply propext
      obtain ⟨z,hz,hx⟩ := hx
      exact iff_of_true (Set.mem_iUnion₂.mpr ⟨z,hz,hx⟩) (Set.mem_univ x))
  have hD : (B:Set (Addr V)).PairwiseDisjoint (mesh r) :=
    fun z _ y _ hne=>mesh_disjoint hr (mem_univ _) (mem_univ _) hne
  rw [←setIntegral_univ,←setIntegral_congr_set hCover,
    integral_biUnion_finset B (fun z _=>mesh_measurable r z) hD (fun _ _=>hI.integrableOn),
    Finset.mul_sum]
  refine Finset.sum_le_sum (fun z hz=>?_ )
  have hP (x : V) (hx : x∈mesh r z) : F x≤Real.exp D*F (corner r z) := by
    have H : Real.log (F x)≤D+Real.log (F (corner r z)) := by linarith only [hOsc z hz x hx]
    have H' := Real.exp_le_exp.mpr H
    rwa [Real.exp_add,Real.exp_log (hPos x),Real.exp_log (hPos (corner r z))] at H'
  have HH : (∫ x in mesh r z,F x ∂ν)≤∫ _x in mesh r z,Real.exp D*F (corner r z) ∂ν :=
    setIntegral_mono_on hI.integrableOn (integrable_const _) (mesh_measurable r z) hP
  rw [setIntegral_const,smul_eq_mul] at HH
  refine HH.trans ?_
  have HT := mul_le_mul_of_nonneg_right (mass_le_max_mass ν r z)
    (mul_nonneg (Real.exp_pos D).le (hPos (corner r z)).le)
  convert HT using 1; ring

theorem max_mass_from_true_phase_test (ν μ : Measure V) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {R r : ℝ} (hr : 0<r) (hB : ∀ᵐ x ∂ν,‖x‖≤R) (F : V→ℝ)
    (hI : Integrable F ν) (hJ : Integrable F μ) (hPos : ∀ x,0<F x) {D a : ℝ}
    (ha : 0<a) (hMass : ∀ z∈occupied ν R r,a≤μ.real (mesh r z))
    (hOsc : ∀ z∈occupied ν R r,∀ x∈mesh r z,
      |Real.log (F x)-Real.log (F (corner r z))|≤D)
    (hNorm : (∫ x,F x ∂μ)=1) :
    a*(∫ x,F x ∂ν)≤Real.exp (2*D)*maxMass ν r := by
  let B := occupied ν R r
  have hU := positive_test_from_occupied ν hr hB F hI hPos (fun z hz x hx=>(abs_le.mp (hOsc z hz x hx)).2)
  have hM := center_sum_from_positive_test μ B (mesh r) (corner r) F (fun z _=>mesh_measurable r z)
    (fun z _ y _ hne=>mesh_disjoint hr (mem_univ _) (mem_univ _) hne) hJ hPos ha hMass
    (fun z hz x hx=>by linarith only [(abs_le.mp (hOsc z hz x hx)).1])
  rw [hNorm,mul_one] at hM
  have hM₀ : 0≤maxMass ν r :=
    measureReal_nonneg.trans (mass_le_max_mass ν r (fun _=>0))
  have H := hU.trans (mul_le_mul_of_nonneg_left hM (mul_nonneg (Real.exp_pos D).le hM₀))
  have H' := mul_le_mul_of_nonneg_left H ha.le
  refine H'.trans_eq ?_
  rw [show 2*D=D+D by ring,Real.exp_add]
  field_simp [ha.ne']

theorem good_cell_card_from_phase_test (ν μ : Measure V)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {R r : ℝ} (hr : 0<r) (F : V→ℝ) (hJ : Integrable F μ) (hPos : ∀ x,0<F x)
    {D a T : ℝ} (ha : 0<a) (hMass : ∀ z∈occupied ν R r,a≤μ.real (mesh r z))
    (hOsc : ∀ z∈occupied ν R r,∀ x∈mesh r z,
      |Real.log (F x)-Real.log (F (corner r z))|≤D)
    (hNorm : (∫ x,F x ∂μ)=1) (B : Finset (Addr V)) (hB : B⊆occupied ν R r)
    (hGood : ∀ z∈B,∃ x∈mesh r z,Real.exp T≤F x) :
    (B.card:ℝ)*a≤Real.exp (2*D-T) := by
  have hM := center_sum_from_positive_test μ B (mesh r) (corner r) F (fun z _=>mesh_measurable r z)
    (fun z _ y _ hne=>mesh_disjoint hr (mem_univ _) (mem_univ _) hne) hJ hPos ha
    (fun z hz=>hMass z (hB hz))
    (fun z hz x hx=>by linarith only [(abs_le.mp (hOsc z (hB hz) x hx)).1])
  rw [hNorm,mul_one] at hM
  have hPoint (z : Addr V) (hz : z∈B) : Real.exp (T-D)≤F (corner r z) := by
    obtain ⟨x,hx,hh⟩ := hGood z hz
    have hLog := Real.log_le_log (Real.exp_pos T) hh
    rw [Real.log_exp] at hLog
    have H := Real.exp_le_exp.mpr (show T-D≤Real.log (F (corner r z)) from by
      linarith only [hLog,(abs_le.mp (hOsc z (hB hz) x hx)).2])
    rwa [Real.exp_log (hPos _)] at H
  have H := (Finset.sum_le_sum hPoint).trans hM
  simp only [Finset.sum_const,nsmul_eq_mul] at H
  have H' := (le_div_iff₀ ha).mp H
  have HH := mul_le_mul_of_nonneg_right H' (Real.exp_pos (-(T-D))).le
  have hMul : Real.exp (T-D)*Real.exp (-(T-D))=1 := by
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [show (B.card:ℝ)*Real.exp (T-D)*a*Real.exp (-(T-D))=
    (B.card:ℝ)*a*(Real.exp (T-D)*Real.exp (-(T-D))) by ring,
    hMul,mul_one,←Real.exp_add,show D+ -(T-D)=2*D-T by ring] at HH
  exact HH

#print axioms max_mass_from_true_phase_test
#print axioms good_cell_card_from_phase_test
end PeakFlat.PhaseTestCellBridge
