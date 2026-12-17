import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
From a summable L¹ estimate on frequency differences to absolute continuity.
Signed, not necessarily positive, approximating kernels are allowed.
-/

open Filter Topology MeasureTheory
open scoped NNReal

namespace MultiplicativeConvolutions

theorem telescoping_tail {u b : ℕ → ℝ} {v : ℝ}
    (hu : Tendsto u atTop (𝓝 v))
    (hb : Summable b) (h : ∀ n, dist (u n) (u (n+1)) ≤ b n) (N : ℕ) :
    dist (u N) v ≤ ∑' k, b (k+N) := by
  simpa only [Nat.add_comm N] using dist_le_tsum_of_dist_le_of_tendsto b h hb hu N

variable {Ω : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace Ω] [OpensMeasurableSpace Ω]
  {μ ν : Measure Ω}

/-- A real test of magnitude at most one loses no more than the sum of
the L¹ norms of the omitted bands. -/
theorem test_tail (f : ℕ → Ω → ℝ) (hf : ∀ n, Integrable (f n) ν)
    (hs : Summable fun n => ∫ x, ‖f (n+1) x - f n x‖ ∂ν)
    {g : Ω → ℝ} (hg : Continuous g) (hg1 : ∀ x, ‖g x‖ ≤ 1)
    (hw : Tendsto (fun n => ∫ x, g x * f n x ∂ν) atTop (𝓝 (∫ x, g x ∂μ)))
    (N : ℕ) :
    dist (∫ x, g x * f N x ∂ν) (∫ x, g x ∂μ) ≤
      ∑' k, ∫ x, ‖f (k+N+1) x - f (k+N) x‖ ∂ν := by
  have hi (n : ℕ) : Integrable (fun x => g x * f n x) ν :=
    (hf n).bdd_mul hg.aestronglyMeasurable (Eventually.of_forall hg1)
  refine telescoping_tail hw hs (fun n => ?_) N
  rw [dist_comm, dist_eq_norm, ← integral_sub (hi (n+1)) (hi n)]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono ((hi (n+1)).sub (hi n)).norm ((hf (n+1)).sub (hf n)).norm ?_)
  intro x
  change ‖g x * f (n+1) x - g x * f n x‖ ≤ ‖f (n+1) x - f n x‖
  rw [← mul_sub, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hg1 x)

theorem ac_of_summable_bands [IsFiniteMeasure μ] [μ.WeaklyRegular] (f : ℕ → Ω → ℝ)
    (hf : ∀ n, Integrable (f n) ν)
    (hs : Summable fun n => ∫ x, ‖f (n+1) x - f n x‖ ∂ν)
    (hw : ∀ g : Ω → ℝ, Continuous g → (∀ x, ‖g x‖ ≤ 1) →
      Tendsto (fun n => ∫ x, g x * f n x ∂ν) atTop (𝓝 (∫ x, g x ∂μ))) :
    μ ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hzero => ?_
  by_contra hn
  obtain ⟨F, hFA, hF, hp⟩ := hA.exists_lt_isClosed_of_ne_top (measure_ne_top μ A)
    (pos_iff_ne_zero.mpr hn)
  have hF0 : ν F = 0 := measure_mono_null hFA hzero
  let δ (n : ℕ) := (1 : ℝ) / (n+1)
  have hδ (n : ℕ) : 0 < δ n := Nat.one_div_pos_of_nat
  have htδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let g (n : ℕ) (x : Ω) : ℝ := thickenedIndicator (hδ n) F x
  have hg (n : ℕ) : Continuous (g n) :=
    NNReal.continuous_coe.comp (thickenedIndicator (hδ n) F).continuous
  have hg1 (n : ℕ) (x : Ω) : ‖g n x‖ ≤ 1 := by
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast thickenedIndicator_le_one (hδ n) F x
  have hμ : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (μ.real F)) :=
    tendsto_integral_thickenedIndicator_of_isClosed μ hF hδ htδ
  have hν (N : ℕ) : Tendsto (fun n => ∫ x, g n x * f N x ∂ν) atTop (𝓝 0) := by
    have hpt : ∀ᵐ x ∂ν, Tendsto (fun n => g n x * f N x) atTop (𝓝 ((fun _ : Ω => (0 : ℝ)) x)) := by
      have ha : ∀ᵐ x ∂ν, x ∉ F := by simpa [ae_iff] using hF0
      filter_upwards [ha] with x hx
      have ht := (tendsto_pi_nhds.mp (thickenedIndicator_tendsto_indicator_closure hδ htδ F) x)
      rw [hF.closure_eq, Set.indicator_of_notMem hx] at ht
      simpa [g] using (NNReal.tendsto_coe.mpr ht).mul_const (f N x)
    have ht := tendsto_integral_of_dominated_convergence (fun x => ‖f N x‖)
      (fun n => (hg n).aestronglyMeasurable.mul (hf N).aestronglyMeasurable)
      (hf N).norm (fun n => Eventually.of_forall fun x => by
        rw [Pi.mul_apply, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hg1 n x)) hpt
    simpa using ht
  have hz : dist 0 (μ.real F) ≤ 0 := by
    refine ge_of_tendsto' (tendsto_sum_nat_add
      (fun k => ∫ x, ‖f (k+1) x - f k x‖ ∂ν)) fun N => ?_
    exact le_of_tendsto' ((hν N).dist hμ) fun n =>
      test_tail f hf hs (hg n) (hg1 n) (hw _ (hg n) (hg1 n)) N
  have heq := (dist_eq_zero.mp (le_antisymm hz dist_nonneg)).symm
  exact hp.ne' ((measureReal_eq_zero_iff (measure_ne_top μ F)).mp heq)

end MultiplicativeConvolutions
