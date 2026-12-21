import SliceCoarea.Null

/-! From upper density control on arbitrarily small uncentred sets to a
sharp comparison against Hausdorff measure. No factor from ball radii
appears in this direction. -/

noncomputable section

namespace SliceCoarea

open Filter MeasureTheory Set TopologicalSpace Metric
open scoped Topology ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {s V : Set X} {d : ℝ} {K r : ℝ≥0∞}

/-- A bound at x up to a fixed threshold. -/
def SmallAt (μ : Measure X) (d : ℝ) (K r : ℝ≥0∞) (x : X) : Prop :=
  ∀ t : Set X, x ∈ t → ediam t ≤ r → μ t ≤ K * ediam t ^ d

theorem restrict_density_le (hk : K ≠ ∞) (hp : 0 < K) (hr : 0 < r)
    (hV : ∀ x ∈ V, SmallAt μ d K r x) :
    K⁻¹ • μ.restrict V ≤ μH[d] := by
  refine Measure.le_hausdorffMeasure d _ r hr ?_
  intro t ht
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_le_iff hp.ne' hk]
  refine (measure_mono (subset_closure (s := t))).trans ?_
  rw [Measure.restrict_apply isClosed_closure.measurableSet]
  rcases (closure t ∩ V).eq_empty_or_nonempty with he | ⟨x, hxt, hxV⟩
  · simp [he]
  have hl := hV x hxV (closure t) hxt (by rwa [ediam_closure])
  rw [ediam_closure] at hl
  exact (measure_mono inter_subset_left).trans hl

theorem le_hausdorff_of_ae (hk : K ≠ ∞) (hp : 0 < K)
    (hs : MeasurableSet s)
    (ha : ∀ᵐ x ∂μ, x ∈ s → ∃ r > 0, SmallAt μ d K r x) :
    μ s ≤ K * μH[d] s := by
  let r (n : ℕ) := ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hpos (n : ℕ) : 0 < r n := ENNReal.ofReal_pos.mpr (by positivity)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r] using ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let V (n : ℕ) := {x ∈ s | SmallAt μ d K (r n) x}
  have hmono : Monotone V := by
    intro i j hij x hx
    have hrle : r j ≤ r i := ENNReal.ofReal_le_ofReal
      (one_div_le_one_div_of_le (by positivity) (by gcongr))
    exact ⟨hx.1, fun t hxt ht => hx.2 t hxt (ht.trans hrle)⟩
  have hcov : s ≤ᶠ[ae μ] ⋃ n, V n := by
    filter_upwards [ha] with x hx
    intro hxs
    obtain ⟨δ, hδ, h⟩ := hx hxs
    obtain ⟨n, hn⟩ := (hr.eventually (gt_mem_nhds hδ)).exists
    exact mem_iUnion.mpr ⟨n, hxs, fun t hxt ht => h t hxt (ht.trans hn.le)⟩
  refine (measure_mono_ae hcov).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun n => ?_
  have hn : (K⁻¹ • μ.restrict (V n)) s ≤ μH[d] s :=
    restrict_density_le hk hp (hpos n) (fun _ hx => hx.2) s
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs,
    inter_eq_self_of_subset_right (show V n ⊆ s from fun _ hx => hx.1),
    ENNReal.inv_mul_le_iff hp.ne' hk] at hn
  exact hn

end SliceCoarea
