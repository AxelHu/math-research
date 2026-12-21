import SliceCoarea.Fine
import SliceCoarea.Small

/-! An identity of measures from upper density bounds and a fine family of
near-extremal compact pieces. The coefficient may be infinite. -/

noncomputable section

namespace SliceCoarea

open Filter MeasureTheory Set TopologicalSpace Metric
open scoped Topology ENNReal

theorem close_bound {a x y : ℝ≥0∞} (ha : a ≠ ∞) (hy : y ≠ ∞)
    (h : ∀ c : ℝ≥0∞, a < c → c ≠ ∞ → x ≤ c * y) :
    x ≤ a * y := by
  let r (n : ℕ) := ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r] using ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht := hr.const_add a
  rw [add_zero] at ht
  refine ge_of_tendsto' ((ENNReal.continuous_mul_const hy).continuousAt.tendsto.comp ht) ?_
  intro n
  have hpos : 0 < r n := ENNReal.ofReal_pos.mpr (by positivity)
  exact h _ (ENNReal.lt_add_right ha hpos.ne')
    (ENNReal.add_ne_top.mpr ⟨ha, ENNReal.ofReal_ne_top⟩)

variable {X ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Countable ι]
  {μ : Measure X} [IsFiniteMeasure μ] [μ.OuterRegular] {S : Set X}
  {B : ι → Set X} {d : ℝ} {M : ℝ≥0∞}

/-- Here S is the geometric fibre and μ the Jacobian-weighted conditional
measure relative to Lebesgue measure. The absolute continuity input removes
points of the geometric fibre missed by the fine family. -/
theorem identity_of_density_tests (hd : 0 < d) (hM : 0 < M)
    (hS : MeasurableSet S) (hsupp : ∀ᵐ x ∂μ, x ∈ S)
    (hdom : (μH[d]).restrict S ≪ μ)
    (hc : ∀ i, IsCompact (B i))
    (hf : ∀ K : ℝ≥0∞, M⁻¹ < K → K ≠ ∞ → ∀ᵐ x ∂μ, FineAt B (high μ B d K) x)
    (ha : ∀ K : ℝ≥0∞, M < K → K ≠ ∞ → ∀ᵐ x ∂μ, ∃ r > 0, SmallAt μ d K r x) :
    (μH[d]).restrict S = M⁻¹ • μ := by
  refine Measure.ext fun t ht => ?_
  rw [Measure.restrict_apply ht, Measure.smul_apply, smul_eq_mul]
  have hleft : μH[d] (t ∩ S) ≤ M⁻¹ * μ t := by
    refine close_bound (ENNReal.inv_ne_top.mpr hM.ne') (measure_ne_top μ t) ?_
    intro K hK hKf
    have hgood : ∀ᵐ x ∂(μH[d]).restrict S, FineAt B (high μ B d K) x :=
      hdom.ae_le (hf K hK hKf)
    let A := {x | ¬ FineAt B (high μ B d K) x}
    have hnull : μH[d] (A ∩ S) = 0 := by
      rw [← Measure.restrict_apply' hS]
      exact ae_iff.mp hgood
    rw [← measure_diff_null (s := t ∩ S) hnull]
    have hv : (t ∩ S) \ (A ∩ S) ⊆ t := fun _ hx => hx.1.1
    refine (hausdorff_le hd hKf hc ?_).trans
      (mul_le_mul_right (measure_mono hv) K)
    intro x hx
    by_contra h
    exact hx.2 ⟨h, hx.1.2⟩
  refine le_antisymm hleft ?_
  by_cases hMt : M = ∞
  · simp [hMt]
  rw [ENNReal.inv_mul_le_iff hM.ne' hMt]
  have hfin : μH[d] (t ∩ S) ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hM.ne') (measure_ne_top μ t)) hleft
  refine close_bound hMt hfin ?_
  intro K hK hKf
  have hm : μ t ≤ μ (t ∩ S) :=
    measure_mono_ae (hsupp.mono fun _ hx hxt => ⟨hxt, hx⟩)
  refine hm.trans (le_hausdorff_of_ae hKf (hM.trans hK) (ht.inter hS) ?_)
  exact (ha K hK hKf).mono fun _ hx _ => hx

end SliceCoarea
