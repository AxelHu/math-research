import RankTwoDynamics.TopPair

/-! Two lower bounds on crossing probability. The first uses any
single internal point. The second keeps the largest remaining mass
to control the entire residual diagonal, including diffuse parts. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory Filter Topology

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)

include op in
theorem crossing_lower (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {x : X} (hx : x ∈ interiorSet D) {b : ℝ}
    (hb : ∀ y ∈ interiorSet D, y ≠ x → point μ y ≤ b) :
    internal D μ ^ 2 - point μ x ^ 2 - b * (internal D μ - point μ x) ≤ prob μ := by
  have hm := D.measurable_crossings op hd
  haveI := D.measurable_singletons hm hd
  let r := internal D μ
  let a := point μ x
  let f := fun z => bit (interiorSet D) z * (r-b)
  let g := fun z => bit {x} z * (b-a)
  have hi : Integrable (bit (interiorSet D)) (μ : Measure X) :=
    (integrable_const _).indicator (interior_measurable D hd)
  have hj : Integrable (bit {x}) (μ : Measure X) :=
    (integrable_const _).indicator (measurableSet_singleton x)
  have hf : Integrable f (μ : Measure X) := hi.mul_const _
  have hg : Integrable g (μ : Measure X) := hj.mul_const _
  have hc : f + g ≤ degree μ Set.univ := by
    intro z
    rw [Pi.add_apply]
    unfold f g
    by_cases he : z = x
    · rw [he, bit, Set.indicator_of_mem hx, bit,
        Set.indicator_of_mem (Set.mem_singleton x), degree_eq D op μ hd h hx]
      unfold r a
      linarith only
    rw [bit, bit, Set.indicator_of_notMem (show z ∉ ({x} : Set X) from he),
      zero_mul, add_zero]
    by_cases hz : z ∈ interiorSet D
    · rw [Set.indicator_of_mem hz, one_mul, degree_eq D op μ hd h hz]
      exact sub_le_sub_left (hb z hz he) _
    rw [Set.indicator_of_notMem hz, zero_mul, degree_zero D μ h hz]
  have hh := integral_mono (hf.add hg) (degree_integrable μ hm MeasurableSet.univ) hc
  simp only [Pi.add_apply] at hh
  rw [integral_add hf hg, degree_mean μ hm] at hh
  unfold f g at hh
  rw [integral_mul_const, integral_mul_const, bit_mass (interior_measurable D hd),
    bit_mass (measurableSet_singleton x)] at hh
  change internal D μ * (internal D μ - b) + point μ x * (b - point μ x) ≤ prob μ at hh
  linarith only [hh]

include op in
theorem point_crossing (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {x : X} (hx : x ∈ interiorSet D) :
    2 * point μ x * (internal D μ - point μ x) ≤ prob μ := by
  have hb (y : X) (hy : y ∈ interiorSet D) (he : y ≠ x) :
      point μ y ≤ internal D μ - point μ x :=
    le_sub_iff_add_le.mpr (point_pair_le μ D op hd hy hx he)
  linarith only [crossing_lower μ D op hd h hx hb]

theorem tail_point (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (n : ℕ)
    {x : X} (hx : x ∈ interiorSet D) :
    op.remaining μ n ≤ 2 * (internal D (op.iterate μ n) - point (op.iterate μ n) x) := by
  let f := fun k => 2 * (internal D (op.iterate μ k) - point (op.iterate μ k) x)
  have hstep (k : ℕ) : op.crossingProbability μ k + f (k+1) ≤ f k := by
    unfold f
    rw [op.iterate_succ, internal_step _ D op hd h, point_step _ D op hd h hx]
    rw [show op.crossingProbability μ k = prob (op.iterate μ k) by rfl]
    linarith only [point_crossing (op.iterate μ k) D op hd h hx]
  have ha : Antitone (fun k => f k - op.remaining μ k) := by
    apply antitone_nat_of_succ_le
    intro k
    linarith only [hstep k, op.remaining_step μ (D.summable_crossing op μ hd) k]
  have hz : op.remaining μ n - f n ≤ 0 := by
    refine ge_of_tendsto (D.remaining_tendsto op μ hd) ((eventually_ge_atTop n).mono ?_)
    intro k hk
    have hf : 0 ≤ f k := mul_nonneg (by norm_num) (sub_nonneg.mpr (point_le _ D hx))
    have hh : f k - op.remaining μ k ≤ f n - op.remaining μ n := ha hk
    linarith only [hf, hh]
  exact sub_nonpos.mp hz

end LinearRate.RankTwo
