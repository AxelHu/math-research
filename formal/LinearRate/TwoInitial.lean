import LinearRate.TwoFlat

/-! Exact motion starting at time zero on every finite internal
support. A separate comparison handles the decreasing branch of the
quadratic without any monotonicity assumption on that branch. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X) {S : Finset X}

theorem initial_loss (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hs : supportedInside μ D S) (hm : 2 ≤ S.card) {k : ℕ} (hk : 1 ≤ k) :
    leastMass (flatRatio S.card) k - internal D (op.iterate μ k) ≤ 1 - internal D μ ∧
    (leastMass (flatRatio S.card) k - internal D (op.iterate μ k) = 1 - internal D μ →
      flatInside μ D S) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hb := initial_crossing μ D op hd h hs hm
    change leastMass (flatRatio S.card) (0+1) - internal D (op.uncross μ) ≤ _ ∧
      (leastMass (flatRatio S.card) (0+1) - internal D (op.uncross μ) = _ → _)
    rw [leastMass, leastMass, internal_step μ D op hd h]
    refine ⟨by linarith only [hb.1],fun he => hb.2.mp ?_⟩
    linarith only [he]
  | succ k hk ih =>
    obtain ⟨hc,hu⟩ := flatRatio_bounds hm
    have hcur := supported_iterate μ D op hd h hs k
    have hh := (finite_crossing _ D op hd h hcur hm).1
    have hl : internal D (op.iterate μ k) -
        flatRatio S.card * internal D (op.iterate μ k)^2 ≤
        internal D (op.iterate μ (k+1)) := by
      rw [op.iterate_succ,internal_step _ D op hd h]
      exact sub_le_sub_left hh _
    have hb := leastMass_compare hc hu hk (internal_le D μ)
      (internal_nonneg D _) (internal_le D _) hl ih.1
    exact ⟨hb.1, fun he => ih.2 (hb.2 he)⟩

theorem initial_window (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hs : supportedInside μ D S) (hm : 2 ≤ S.card) {k : ℕ} (hk : 1 ≤ k) :
    tv μ (op.iterate μ k) ≤ 1 - leastMass (flatRatio S.card) k ∧
      (tv μ (op.iterate μ k) = 1 - leastMass (flatRatio S.card) k ↔ flatInside μ D S) := by
  have ht := tv_between μ D op hd h 0 k
  rw [op.iterate_zero,zero_add] at ht
  have he := internal_between op μ D hd h 0 k
  rw [op.iterate_zero,add_zero] at he
  rw [ht, ← he]
  obtain ⟨hl,hu⟩ := initial_loss μ D op hd h hs hm hk
  refine ⟨by linarith only [hl], fun hh => hu ?_, ?_⟩
  · linarith only [hh]
  intro hf
  rw [hf.1, (flat_evolution μ D op hd h hs hm hf k).1]

include op in
theorem flat_exists (hd : Measurable D.dim) (hs : (S : Set X) ⊆ interiorSet D)
    (hm : 0 < S.card) :
    ∃ ν : ProbabilityMeasure X, supportedInside ν D S ∧ flatInside ν D S := by
  classical
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  let ρ : Measure X := ∑ x ∈ S, Measure.dirac x
  have hu : ρ Set.univ = S.card := by
    unfold ρ
    rw [Measure.finset_sum_apply]
    simp
  let ν : ProbabilityMeasure X := ⟨(S.card : ℝ≥0∞)⁻¹ • ρ, by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, hu]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hm.ne') (by finiteness)⟩
  have hm' (x : X) (hx : x ∈ S) : point ν x = 1 / (S.card : ℝ) := by
    have he : ρ {x} = 1 := by
      unfold ρ
      rw [Measure.finset_sum_apply,sum_eq_single_of_mem x hx]
      · simp
      intro y _ hy
      simp [hy]
    change ((S.card : ℝ≥0∞)⁻¹ • ρ : Measure X).real {x} = _
    rw [measureReal_def, Measure.smul_apply, smul_eq_mul, he, mul_one,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  have total : ∑ x ∈ S, point ν x = 1 := by
    rw [sum_congr rfl hm', sum_const, nsmul_eq_mul, one_div,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne')]
  have hn : 0 ≤ (ν : Measure X).real (interiorSet D \ (S : Set X)) := ENNReal.toReal_nonneg
  rw [omitted_mass ν D op hd hs, total] at hn
  have he := le_antisymm (internal_le D ν) (sub_nonneg.mp hn)
  exact ⟨ν,⟨hs,he.trans total.symm⟩,he,hm'⟩

end LinearRate.RankTwo
