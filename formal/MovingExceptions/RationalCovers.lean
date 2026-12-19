import MovingExceptions.BlockCover

/-! Covers of radius N^(-q) and size C N^p give an upper bound
p/q for Hausdorff dimension, including at the endpoint. -/
noncomputable section
namespace MovingExceptions.Fixed
open Module Set MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal

theorem power_cost (p q N : ℕ) (hq : 0 < q) (hn : 0 < N) :
    (((N : ℝ)^q)⁻¹) ^ ((p : ℝ)/q) = ((N : ℝ)^p)⁻¹ := by
  rw [Real.inv_rpow (by positivity),← Real.rpow_natCast_mul (by positivity)]
  rw [mul_div_cancel₀ _ (show (q : ℝ) ≠ 0 by positivity),Real.rpow_natCast]

theorem content_bound {Z : Type*} [PseudoEMetricSpace Z] {p q N C : ℕ}
    (hq : 0 < q) (hn : 0 < N) {ι : Type*} [Fintype ι]
    (U : ι → Set Z) (hc : Fintype.card ι ≤ C*N^p)
    (hr : ∀ i, ediam (U i) ≤ ENNReal.ofReal (((N : ℝ)^q)⁻¹)) :
    ∑ i, ediam (U i) ^ ((p : ℝ)/q) ≤ (C : ℝ≥0∞) := by
  have he : ENNReal.ofReal (((N : ℝ)^q)⁻¹) ^ ((p : ℝ)/q) =
      ENNReal.ofReal (((N : ℝ)^p)⁻¹) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),power_cost p q N hq hn]
  calc
    _ ≤ ∑ _i : ι, ENNReal.ofReal (((N : ℝ)^p)⁻¹) := by
      apply Finset.sum_le_sum
      intro i _
      exact (ENNReal.rpow_le_rpow (hr i) (by positivity)).trans_eq he
    _ = (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (((N : ℝ)^p)⁻¹) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ ((C*N^p : ℕ) : ℝ≥0∞) * ENNReal.ofReal (((N : ℝ)^p)⁻¹) :=
      mul_le_mul_left (Nat.cast_le.mpr hc) _
    _ = (C : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      push_cast
      rw [mul_inv_cancel_right₀ (by positivity),ENNReal.ofReal_natCast]

theorem cover_dimension {Z : Type*} [MetricSpace Z] (S : Set Z)
    {p q C : ℕ} (hq : 0 < q) (ι : ℕ → Type*) [∀ N, Fintype (ι N)]
    (hc : ∀ N, 0 < N → Fintype.card (ι N) ≤ C*N^p)
    (hcover : ∀ N, 0 < N → ∃ U : ι N → Set Z, S ⊆ ⋃ i, U i ∧
      ∀ i, ediam (U i) ≤ ENNReal.ofReal (((N : ℝ)^q)⁻¹)) :
    dimH S ≤ ((p : ℝ≥0)/q : ℝ≥0) := by
  borelize Z
  let N (n : ℕ) : ℕ := 2^n
  have hn (n) : 0 < N n := pow_pos (by decide) n
  let r (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (((N n : ℝ)^q)⁻¹)
  have hr : Tendsto r atTop (𝓝 0) := by
    have ha : Tendsto (fun n => (N n : ℝ)^q) atTop atTop := by
      have hb := tendsto_pow_atTop_atTop_of_one_lt
        (show (1:ℝ) < 2^q by exact one_lt_pow₀ (by norm_num) hq.ne')
      simpa only [N,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm q] using hb
    simpa only [r,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp ha)
  choose U hu hd using fun n => hcover (N n) (hn n)
  have hle := Measure.hausdorffMeasure_le_liminf_sum ((p : ℝ)/q) S r hr U
    (Eventually.of_forall hd) (Eventually.of_forall hu)
  have hlim : ∀ n, (∑ i, ediam (U n i)^((p : ℝ)/q)) ≤ (C : ℝ≥0∞) :=
    fun n => content_bound hq (hn n) (U n) (hc _ (hn n)) (hd n)
  have hfin := hle.trans (liminf_le_of_frequently_le (Eventually.of_forall hlim).frequently)
  apply dimH_le_of_hausdorffMeasure_ne_top
  rw [NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_natCast]
  exact hfin.trans_lt (ENNReal.natCast_lt_top C) |>.ne

end MovingExceptions.Fixed
