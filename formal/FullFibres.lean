import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

open Set Filter MeasureTheory
open scoped Topology ENNReal

/-!
The common subsequence and all-positive-fibres step of *Full-dimensional fibres*.

The index type Y can contain both the compact family of translates and the target point.
The density h i is for the normalised restriction. The common subsequence controls the
unnormalised densities μ(K i) h i needed in the closed-set argument.
-/

noncomputable section

namespace FullFibres

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- The exceptional sets need no independence across tests or across levels. -/
theorem common_tail (P : Measure Ω) (E : ℕ → ℕ → Set Ω) (δ : ℕ → ℝ≥0∞)
    (hδ : ∑' n, δ n ≠ ∞) (hbound : ∀ i n, P (E i n) ≤ δ n) :
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∃ᶠ i in atTop, ∀ n ≥ N, ω ∉ E i n := by
  rw [ae_iff]
  apply le_antisymm _ (zero_le _)
  apply ge_of_tendsto (ENNReal.tendsto_sum_nat_add δ hδ)
  refine Eventually.of_forall fun N => ?_
  let B : ℕ → Set Ω := fun M => {ω | ∀ i ≥ M, ∃ n ≥ N, ω ∈ E i n}
  have hmono : Monotone B := by
    intro a b hab ω hω i hi
    exact hω i (hab.trans hi)
  refine le_trans (b := P (⋃ M, B M)) (measure_mono ?_) ?_
  · intro ω hω
    have h : ¬ ∃ᶠ i in atTop, ∀ n ≥ N, ω ∉ E i n := fun e => hω ⟨N, e⟩
    rw [frequently_atTop] at h
    push Not at h
    obtain ⟨M, hM⟩ := h
    exact mem_iUnion.mpr ⟨M, hM⟩
  rw [hmono.measure_iUnion]
  refine iSup_le fun M => ?_
  calc
    P (B M) ≤ P (⋃ k, E M (k + N)) := by
      apply measure_mono
      intro ω hω
      obtain ⟨n, hn, hw⟩ := hω M le_rfl
      exact mem_iUnion.mpr ⟨n - N, by rwa [Nat.sub_add_cancel hn]⟩
    _ ≤ ∑' k, P (E M (k + N)) := measure_iUnion_le _
    _ ≤ ∑' k, δ (k + N) := ENNReal.tsum_le_tsum fun k => hbound _ _

/-- At any fixed smoothing scale the only cost of a restriction is its missing mass
times a bound on the kernel. No regularity in the parameter y is required. -/
theorem fixed_stage (μ : Measure X) [IsProbabilityMeasure μ] (K : ℕ → Set X)
    (hK : ∀ i, MeasurableSet (K i)) (hmass : Tendsto (fun i => μ.real (K i)) atTop (𝓝 1))
    (φ : Y → X → ℝ) (hint : ∀ y, Integrable (φ y) μ)
    (hbd : ∃ C, ∀ y x, ‖φ y x‖ ≤ C) :
    TendstoUniformly (fun i y => ∫ x in K i, φ y x ∂μ) (fun y => ∫ x, φ y x ∂μ) atTop := by
  obtain ⟨C, hC⟩ := hbd
  have ht : Tendsto (fun i => C * (1 - μ.real (K i))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hmass).const_mul C
  refine Metric.tendstoUniformly_iff.mpr fun r hr => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with i hi y
  rw [dist_eq_norm, ← integral_add_compl (hK i) (hint y), add_sub_cancel_left]
  apply lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const
    (measure_lt_top μ (K i)ᶜ) (fun x _ => hC y x))
  rw [measureReal_compl (hK i), probReal_univ]
  exact hi

/-- Only increments from n onwards are needed for this error estimate. -/
theorem tail_error (s ε : ℕ → ℝ) (hε : Summable ε) {a : ℝ}
    (ha : Tendsto s atTop (𝓝 a)) (n : ℕ)
    (hstep : ∀ k ≥ n, dist (s k) (s (k + 1)) ≤ ε k) :
    dist (s n) a ≤ ∑' k, ε (k + n) := by
  have ht : Tendsto (fun k => s (k + n)) atTop (𝓝 a) := ha.comp (tendsto_add_atTop_nat n)
  have hh : ∀ k : ℕ, dist (s (k + n)) (s (k.succ + n)) ≤ ε (k + n) := by
    intro k
    rw [Nat.succ_add]
    exact hstep _ (Nat.le_add_left _ _)
  simpa using dist_le_tsum_of_dist_le_of_tendsto₀ _ hh ((summable_nat_add_iff n).mpr hε) ht

/-- Exchange the smoothing scale with the selected test index. Pointwise limits in the
scale are enough because the summable increment bounds pass to the unrestricted law. -/
theorem uniform_limits (s : ℕ → ℕ → Y → ℝ) (b h : ℕ → Y → ℝ) (g : Y → ℝ)
    (ε : ℕ → ℝ) (hε : Summable ε) (N : ℕ)
    (hstep : ∀ i n, N ≤ n → ∀ y, dist (s i n y) (s i (n + 1) y) ≤ ε n)
    (hfix : ∀ n, TendstoUniformly (fun i => s i n) (b n) atTop)
    (hlim : ∀ i y, Tendsto (fun n => s i n y) atTop (𝓝 (h i y)))
    (hbase : ∀ y, Tendsto (fun n => b n y) atTop (𝓝 (g y))) :
    TendstoUniformly h g atTop := by
  have hbstep (k : ℕ) (hk : N ≤ k) (y : Y) : dist (b k y) (b (k + 1) y) ≤ ε k := by
    apply le_of_tendsto (((hfix k).tendsto_at y).dist ((hfix (k + 1)).tendsto_at y))
    exact Eventually.of_forall fun i => hstep i k hk y
  refine Metric.tendstoUniformly_iff.mpr fun r hr => ?_
  have hr3 : 0 < r / 3 := by linarith
  obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop N).and
    ((tendsto_sum_nat_add ε).eventually (gt_mem_nhds hr3))).exists
  change (∑' k, ε (k + n)) < r / 3 at hn'
  filter_upwards [Metric.tendstoUniformly_iff.mp (hfix n) _ hr3] with i hi y
  have hleft := tail_error _ ε hε (hbase y) n (fun k hk => hbstep k (hn.trans hk) y)
  have hright := tail_error _ ε hε (hlim i y) n (fun k hk => hstep i k (hn.trans hk) y)
  apply lt_of_le_of_lt (dist_triangle4 (g y) (b n y) (s i n y) (h i y))
  rw [dist_comm (g y) (b n y)]
  linarith [hi y]

section ClosedTests

variable [MetricSpace X] [BorelSpace X]

/-- A normalising factor c m recovers the local densities on the closed tests.
For instance c m is the mass of an output ball divided by its volume, and the
approximating probability is the normalised restriction over that ball. -/
theorem mass_one (K : ℕ → Set X) (G : Set X) (hclosed : ∀ i, IsClosed (K i))
    (hsub : ∀ i, K i ⊆ G) (a : ℕ → ℝ) {d : ℝ} (hd : 0 < d)
    (u : ℕ → ℕ) (hu : Tendsto (fun j => a (u j)) atTop (𝓝 d))
    (ν : ProbabilityMeasure X) (σ : ℕ → ProbabilityMeasure X) (c : ℕ → ℝ)
    (hweak : Tendsto σ atTop (𝓝 ν)) (hc : Tendsto c atTop (𝓝 d))
    (ha : ∀ i, Tendsto (fun m => c m * (σ m : Measure X).real (K i)) atTop (𝓝 (a i))) :
    (ν : Measure X).real G = 1 := by
  have hupper (i : ℕ) : a i / d ≤ (ν : Measure X).real (K i) := by
    have hratio : Tendsto (fun m => (σ m : Measure X).real (K i)) atTop (𝓝 (a i / d)) := by
      apply ((ha i).div hc hd.ne').congr'
      filter_upwards [hc.eventually (lt_mem_nhds hd)] with m hm
      exact mul_div_cancel_left₀ _ (ne_of_gt hm)
    have he : Tendsto (fun m => (σ m : Measure X) (K i)) atTop
        (𝓝 (ENNReal.ofReal (a i / d))) := by
      apply (ENNReal.tendsto_ofReal hratio).congr'
      exact Eventually.of_forall fun _ => ofReal_measureReal
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top (ν : Measure X) (K i))).mp
    rw [← he.limsup_eq]
    exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hweak (hclosed i)
  apply le_antisymm measureReal_le_one
  have ht : Tendsto (fun j => a (u j) / d) atTop (𝓝 1) := by
    simpa only [div_self hd.ne'] using hu.div_const d
  exact le_of_tendsto ht (Eventually.of_forall fun j =>
    (hupper (u j)).trans (measureReal_mono (hsub (u j))))

/-- From single-restriction stage tests to mass one on the same good set for every
positive-density parameter. All quantifiers over y, ν and σ are inside the a.s. event. -/
theorem all_positive_fibres
    (P : Measure Ω) (E : ℕ → ℕ → Set Ω) (δ : ℕ → ℝ≥0∞)
    (hδ : ∑' n, δ n ≠ ∞) (hbound : ∀ i n, P (E i n) ≤ δ n)
    (μ : Measure X) [IsProbabilityMeasure μ] (K : ℕ → Set X) (G : Set X)
    (hclosed : ∀ i, IsClosed (K i)) (hsub : ∀ i, K i ⊆ G)
    (hpos : ∀ i, 0 < μ.real (K i))
    (hmass : Tendsto (fun i => μ.real (K i)) atTop (𝓝 1))
    (ε : ℕ → ℝ) (hε : Summable ε)
    (φ : Ω → ℕ → Y → X → ℝ) (h : Ω → ℕ → Y → ℝ) (g : Ω → Y → ℝ)
    (hkernel : ∀ᵐ ω ∂P, ∀ n, (∀ y, Integrable (φ ω n y) μ) ∧
      ∃ C, ∀ y x, ‖φ ω n y x‖ ≤ C)
    (hstep : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ i, ω ∉ E i n → ∀ y,
      dist ((∫ x in K i, φ ω n y x ∂μ) / μ.real (K i))
           ((∫ x in K i, φ ω (n + 1) y x ∂μ) / μ.real (K i)) ≤ ε n)
    (hlim : ∀ᵐ ω ∂P, ∀ i y, Tendsto (fun n =>
        (∫ x in K i, φ ω n y x ∂μ) / μ.real (K i))
      atTop (𝓝 (h ω i y)))
    (hbase : ∀ᵐ ω ∂P, ∀ y, Tendsto (fun n => ∫ x, φ ω n y x ∂μ) atTop (𝓝 (g ω y))) :
    ∀ᵐ ω ∂P, ∃ u : ℕ → ℕ, StrictMono u ∧
      TendstoUniformly (fun j y => μ.real (K (u j)) * h ω (u j) y)
        (g ω) atTop ∧
      ∀ y, 0 < g ω y → ∀ (ν : ProbabilityMeasure X)
        (σ : ℕ → ProbabilityMeasure X) (c : ℕ → ℝ),
        Tendsto σ atTop (𝓝 ν) → Tendsto c atTop (𝓝 (g ω y)) →
        (∀ i, Tendsto (fun m => c m * (σ m : Measure X).real (K i))
          atTop (𝓝 (μ.real (K i) * h ω i y))) → (ν : Measure X) G = 1 := by
  filter_upwards [common_tail P E δ hδ hbound, hkernel, hstep, hlim, hbase]
    with ω htail hk hs hl hb
  obtain ⟨N, hN⟩ := htail
  obtain ⟨u, hu, hgood⟩ := extraction_of_frequently_atTop hN
  obtain ⟨M, hM⟩ := eventually_atTop.1 hs
  have hconv : TendstoUniformly (fun j y => μ.real (K (u j)) * h ω (u j) y)
        (g ω) atTop := by
    apply uniform_limits
      (fun j n y => ∫ x in K (u j), φ ω n y x ∂μ) (fun n y => ∫ x, φ ω n y x ∂μ)
      _ _ ε hε (max N M) _ _ _ hb
    · intro j n hn y
      have htest := hM n ((le_max_right N M).trans hn) _ (hgood j n ((le_max_left N M).trans hn)) y
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (hpos (u j))] at htest
      rw [Real.dist_eq]
      exact (le_div_iff₀ (hpos (u j)) |>.mpr
        (mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one)).trans htest
    · intro n
      apply fixed_stage μ (fun j => K (u j)) (fun j => (hclosed (u j)).measurableSet)
        (hmass.comp hu.tendsto_atTop) (φ ω n) (hk n).1 (hk n).2
    · intro j y
      simpa only [mul_div_cancel₀ _ (hpos (u j)).ne'] using
        (hl (u j) y).const_mul (μ.real (K (u j)))
  refine ⟨u, hu, hconv, ?_⟩
  intro y hy ν σ c hweak hc hd
  apply (ENNReal.toReal_eq_one_iff _).mp
  exact mass_one K G hclosed hsub (fun i => μ.real (K i) * h ω i y) hy u
    (hconv.tendsto_at y) ν σ c hweak hc hd

end ClosedTests

end FullFibres
