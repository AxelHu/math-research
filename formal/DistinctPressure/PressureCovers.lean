import DistinctPressure.PressureMetric

/-! Critical exponents of internal covering numbers. Occasional bounds
mean arbitrarily small radii, uniform bounds mean all radii below one.
The Hausdorff comparison uses finite minimal covers and Mathlib's
Hausdorff measure directly. -/

noncomputable section
namespace DistinctPressure.Pressure.Covers
open Metric Filter MeasureTheory MeasureTheory.Measure
open scoped Classical Topology ENNReal NNReal

variable {X : Type*} [MetricSpace X] {K : Set X} {C s : ℝ}

def Cost (K : Set X) (s C : ℝ) (r : ℝ≥0) : Prop :=
  ∃ k : ℕ, coveringNumber r K ≤ ↑k ∧ (k : ℝ) * (r : ℝ) ^ s ≤ C

def Occasional (K : Set X) (s : ℝ) : Prop :=
  ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → ∃ r : ℝ≥0, 0 < (r : ℝ) ∧ (r : ℝ) < δ ∧ Cost K s C r

def Uniform (K : Set X) (s : ℝ) : Prop :=
  ∃ C : ℝ, ∀ r : ℝ≥0, 0 < (r : ℝ) → (r : ℝ) < 1 → Cost K s C r

theorem Uniform.occasionally (h : Uniform K s) : Occasional K s := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun δ hδ => ?_⟩
  obtain ⟨r, hr, hr'⟩ := exists_between (show 0 < min δ 1 from lt_min hδ zero_lt_one)
  exact ⟨⟨r, hr.le⟩, hr, (lt_min_iff.mp hr').1, hC _ hr (lt_min_iff.mp hr').2⟩

theorem Cost.centers {r : ℝ≥0} (h : Cost K s C r) :
    ∃ V : Finset X, IsCover r K (V : Set X) ∧ (V.card : ℝ) * (r : ℝ) ^ s ≤ C := by
  obtain ⟨k, hk, hc⟩ := h
  have hfin : coveringNumber r K ≠ ⊤ := ne_of_lt (hk.trans_lt (ENat.coe_lt_top _))
  have hf := finite_minimalCover (A := K) (ε := r)
  have hcard : hf.toFinset.card ≤ k := by
    apply ENat.coe_le_coe.mp
    rw [← hf.encard_eq_coe_toFinset_card, encard_minimalCover hfin]
    exact hk
  refine ⟨hf.toFinset, ?_, ?_⟩
  · rw [hf.coe_toFinset]
    exact isCover_minimalCover hfin
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
      (Real.rpow_nonneg r.coe_nonneg s)).trans hc

theorem sum_cost (hs : 0 ≤ s) {V : Finset X} {r : ℝ≥0}
    (hc : (V.card : ℝ) * (r : ℝ) ^ s ≤ C) :
    (∑ x : ↥V, ediam (closedEBall x.val ↑r) ^ s) ≤ ENNReal.ofReal (2^s * C) := by
  calc
    _ ≤ ∑ _x : ↥V, ENNReal.ofReal (((2 : ℝ) * r) ^ s) := by
      refine Finset.sum_le_sum ?_
      intro x _
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hs,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
      exact ENNReal.rpow_le_rpow ediam_closedEBall_le hs
    _ = ENNReal.ofReal ((V.card : ℝ) * ((2 : ℝ) * r) ^ s) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [Real.mul_rpow (by norm_num) r.coe_nonneg, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hc (by positivity)

/-- Costs bounded even on a sparse sequence of radii force the same
Hausdorff upper bound. No uniformity in consecutive scales is needed. -/
theorem Occasional.dimH_le (h : Occasional K s) (hs : 0 ≤ s) :
    dimH K ≤ ENNReal.ofReal s := by
  borelize X
  obtain ⟨C, hC⟩ := h
  choose r _hr hr' hc using fun n : ℕ => hC (1 / ((n : ℝ) + 1)) (by positivity)
  choose V hcover hcost using fun n => (hc n).centers
  let ρ := fun n => ENNReal.ofReal (2 * (r n : ℝ))
  let pieces := fun n (x : ↥(V n)) => closedEBall x.val (r n : ℝ≥0∞)
  have hlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (r n).coe_nonneg) (fun n => (hr' n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (hlim.const_mul (2 : ℝ))
  have hd : ∀ᶠ n in atTop, ∀ x : ↥(V n), ediam (pieces n x) ≤ ρ n := by
    filter_upwards with n x
    rw [show ρ n = 2 * (r n : ℝ≥0∞) by
      simp [ρ, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]]
    exact ediam_closedEBall_le
  have hu : ∀ᶠ n in atTop, K ⊆ ⋃ x, pieces n x := by
    filter_upwards with n y hy
    obtain ⟨x, hx, hd'⟩ := hcover n hy
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hd'⟩
  have hm : μH[s] K ≤ ENNReal.ofReal (2^s * C) := by
    refine (hausdorffMeasure_le_liminf_sum s K ρ hρ pieces hd hu).trans ?_
    exact (liminf_le_liminf (Eventually.of_forall (fun n => sum_cost hs (hcost n)))).trans_eq
      (liminf_const _)
  let t : ℝ≥0 := ⟨s, hs⟩
  have hfin : μH[(t : ℝ)] K ≠ ∞ := ne_of_lt (hm.trans_lt ENNReal.ofReal_lt_top)
  simpa [t, ← ENNReal.ofReal_coe_nnreal] using dimH_le_of_hausdorffMeasure_ne_top hfin

end DistinctPressure.Pressure.Covers
