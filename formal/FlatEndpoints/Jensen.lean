import Mathlib

/-! A finite-subset form of Jensen's inequality. Only simple zeros are counted. -/

noncomputable section

open Real Filter Topology Set MeasureTheory Metric

namespace FlatEndpoints

open MeromorphicOn

variable {F : ℂ → ℂ} {R : ℝ}

private theorem multiplicity (hF : AnalyticOnNhd ℂ F univ) (h0 : F 0 = 1) (z : ℂ)
    (hz : z ∈ closedBall (0 : ℂ) |R|) (hf : F z = 0) :
    (1 : ℝ) ≤ (divisor F (closedBall (0 : ℂ) |R|) z : ℝ) := by
  have h : analyticOrderAt F 0 = 0 :=
    (hF 0 (mem_univ _)).analyticOrderAt_eq_zero.mpr (by simp [h0])
  have hfin := hF.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (mem_univ 0) (mem_univ z) (by simp [h])
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  have hpos : n ≠ 0 := by
    intro he
    apply (hF z (mem_univ _)).analyticOrderAt_ne_zero.mpr hf
    rw [← hn, he, Nat.cast_zero]
  have hM : MeromorphicOn F (closedBall (0 : ℂ) |R|) :=
    (hF.mono (subset_univ _)).meromorphicOn
  rw [hM.divisor_apply hz, (hF z (mem_univ _)).meromorphicOrderAt_eq, ← hn,
    ENat.map_coe, WithTop.untop₀_coe]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hpos

theorem finite_jensen (hF : AnalyticOnNhd ℂ F univ) (h0 : F 0 = 1) (hR : 0 < R)
    (Z : Finset ℂ) (hz : ∀ z ∈ Z, ‖z‖ ≤ R ∧ F z = 0) :
    ∑ z ∈ Z, log (R / ‖z‖) ≤ circleAverage (fun z ↦ log ‖F z‖) 0 R := by
  classical
  let K := closedBall (0 : ℂ) |R|
  let D := divisor F K
  let w := fun z : ℂ ↦ (D z : ℝ) * log (R / ‖z‖)
  have hM : MeromorphicOn F K := (hF.mono (subset_univ _)).meromorphicOn
  have hD : 0 ≤ D := AnalyticOnNhd.divisor_nonneg (hF.mono (subset_univ _))
  have h00 : F 0 ≠ 0 := by simp [h0]
  have hZ : D 0 = 0 := by
    have ha := hF 0 (mem_univ _)
    dsimp [D]
    rw [hM.divisor_apply (by simp [K]), ha.meromorphicOrderAt_eq,
      ha.analyticOrderAt_eq_zero.mpr h00]
    simp
  have hw : ∀ z, 0 ≤ w z := by
    intro z
    by_cases hm : z ∈ K
    · by_cases he : z = 0
      · simp [he, w, hZ]
      have hr : ‖z‖ ≤ R := by simpa [K, abs_of_pos hR] using hm
      apply mul_nonneg
      · exact_mod_cast show 0 ≤ D z from hD z
      exact log_nonneg ((one_le_div (norm_pos_iff.mpr he)).mpr hr)
    simp [w, D.apply_eq_zero_of_notMem hm]
  have hf := D.finiteSupport (isCompact_closedBall 0 |R|)
  let S := Z ∪ hf.toFinset
  have hs : Function.support w ⊆ (S : Set ℂ) := by
    intro z h
    have hd : z ∈ D.support := by
      change D z ≠ 0
      intro he
      exact h (by simp [w, he])
    exact Finset.mem_union.mpr (.inr (hf.mem_toFinset.mpr hd))
  have hsum : circleAverage (fun z ↦ log ‖F z‖) 0 R = ∑ z ∈ S, w z := by
    rw [MeromorphicOn.circleAverage_log_norm hR.ne' hM,
      (hF 0 (mem_univ _)).meromorphicTrailingCoeffAt_of_ne_zero h00,
      h0, norm_one, log_one, add_zero, ← finsum_eq_sum_of_support_subset w hs]
    simp only [show divisor F (closedBall (0 : ℂ) |R|) 0 = 0 from hZ,
      Int.cast_zero, zero_mul, add_zero, zero_sub, norm_neg, div_eq_mul_inv, w, D, K]
  rw [hsum]
  refine le_trans (b := ∑ z ∈ Z, w z) (Finset.sum_le_sum ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun z _ _ ↦ hw z))
  intro z h
  obtain ⟨hr, he⟩ := hz z h
  have hn : z ≠ 0 := by rintro rfl; exact h00 he
  have hm : z ∈ K := by simpa [K, abs_of_pos hR] using hr
  exact le_mul_of_one_le_left (log_nonneg ((one_le_div (norm_pos_iff.mpr hn)).mpr hr))
    (multiplicity hF h0 z hm he)

end FlatEndpoints
