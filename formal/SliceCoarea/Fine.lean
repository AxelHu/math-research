import SliceCoarea.Selection

/-! Fine density tests imply the upper Hausdorff bound at the sharp constant.
The high-mass pieces need not contain an ambient ball. -/

noncomputable section

namespace SliceCoarea

open Filter MeasureTheory Set TopologicalSpace Metric
open scoped Topology ENNReal

variable {X ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Countable ι]
  {μ : Measure X} [IsFiniteMeasure μ] {s U : Set X} {B : ι → Set X} {d : ℝ} {K : ℝ≥0∞}

/-- High-density pieces, with K the reciprocal density threshold. -/
def high (μ : Measure X) (B : ι → Set X) (d : ℝ) (K : ℝ≥0∞) : Set ι :=
  {i | ediam (B i) ^ d ≤ K * μ (B i)}

theorem hausdorff_le_open (hd : 0 < d) (hk : K ≠ ∞) (hc : ∀ i, IsCompact (B i))
    (hU : IsOpen U) (hs : s ⊆ U) (hf : ∀ x ∈ s, FineAt B (high μ B d K) x) :
    μH[d] s ≤ K * μ U := by
  classical
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let t (n : ℕ) := {i ∈ high μ B d K | B i ⊆ U ∧ (B i).Nonempty ∧ diam (B i) ≤ r n}
  have hstep (n : ℕ) :
      ∃ u ⊆ t n, μH[d] (s \ ⋃ i : u, B i) = 0 ∧
        ∑' i : u, ediam (B i) ^ d ≤ K * μ U := by
    refine first_selection hd hk hc (t n)
      (fun _ hi => ⟨hi.2.1, hi.2.2.1, hi.1⟩) (r n) (fun _ hi => hi.2.2.2) ?_
    intro x hx ε hε
    obtain ⟨δ, hδ, hxδ⟩ := Metric.isOpen_iff.mp hU x (hs hx)
    have hr : 0 < r n := by unfold r; positivity
    obtain ⟨i, hi, hxi, hdiam⟩ :=
      hf x hx (min ε (min δ (r n))) (lt_min hε (lt_min hδ hr))
    rw [lt_min_iff, lt_min_iff] at hdiam
    have hiU : B i ⊆ U := by
      intro y hy
      exact hxδ (mem_ball.mpr ((dist_le_diam_of_mem (hc i).isBounded hy hxi).trans_lt
        hdiam.2.1))
    exact ⟨i, ⟨hi, hiU, ⟨x, hxi⟩, hdiam.2.2.le⟩, hxi, hdiam.1⟩
  choose u hu hrest hsum using hstep
  let Z := ⋃ n, (s \ ⋃ i : u n, B i)
  have hZ : μH[d] Z = 0 := measure_iUnion_null fun n => hrest n
  have hr : Tendsto (fun n => ENNReal.ofReal (r n)) atTop (𝓝 0) := by
    simpa [r] using ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hdiam : ∀ n, ∀ i : u n, ediam (B i) ≤ ENNReal.ofReal (r n) := by
    intro n i
    have h := ENNReal.ofReal_le_ofReal (hu n i.property).2.2.2
    rw [show ENNReal.ofReal (diam (B i)) = ediam (B i) from
      ENNReal.ofReal_toReal (hc i).isBounded.ediam_ne_top] at h
    exact h
  have hcov : ∀ n, s \ Z ⊆ ⋃ i : u n, B i := by
    intro n x hx
    by_contra h
    exact hx.2 (mem_iUnion.mpr ⟨n, hx.1, h⟩)
  rw [← measure_diff_null (s := s) hZ]
  refine (Measure.hausdorffMeasure_le_liminf_tsum (ι := fun n => u n)
    d (s \ Z) _ hr (fun _ i => B i) (.of_forall hdiam) (.of_forall hcov)).trans ?_
  refine liminf_le_of_le (by isBoundedDefault) ?_
  intro b hb
  obtain ⟨n, hn⟩ := hb.exists
  exact hn.trans (hsum n)

theorem hausdorff_le [μ.OuterRegular] (hd : 0 < d) (hk : K ≠ ∞)
    (hc : ∀ i, IsCompact (B i)) (hf : ∀ x ∈ s, FineAt B (high μ B d K) x) :
    μH[d] s ≤ K * μ s := by
  haveI hreg : (K • μ).OuterRegular := Measure.OuterRegular.smul μ hk
  change μH[d] s ≤ (K • μ) s
  rw [s.measure_eq_iInf_isOpen (K • μ)]
  exact le_iInf₂ fun _ hs => le_iInf fun ho => hausdorff_le_open hd hk hc ho hs hf

end SliceCoarea
