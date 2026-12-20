import LinearRate.TwoLeast

/-! Uniformity on a finite internal support gives the extremizer
at time zero. Both the sum of squares and normalization are needed
to characterize equality. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory Finset

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X) {S : Finset X}

include op in
theorem finite_crossing (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hs : supportedInside μ D S) (hm : 2 ≤ S.card) :
    prob μ ≤ flatRatio S.card * internal D μ ^ 2 ∧
    (prob μ = flatRatio S.card * internal D μ ^ 2 ↔
      ∀ x ∈ S, point μ x = internal D μ / S.card) := by
  have he := finite_variance μ D op hd h hs (by omega)
  change flatRatio S.card * internal D μ ^ 2 - prob μ = _ at he
  have hn (x : X) (_ : x ∈ S) : 0 ≤ (point μ x - internal D μ / S.card)^2 := sq_nonneg _
  refine ⟨sub_nonneg.mp ((sum_nonneg hn).trans he.ge), ?_⟩
  rw [eq_comm, ← sub_eq_zero, he, sum_eq_zero_iff_of_nonneg hn]
  simp only [sq_eq_zero_iff, sub_eq_zero]

include op in
theorem initial_crossing (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hs : supportedInside μ D S) (hm : 2 ≤ S.card) :
    prob μ ≤ flatRatio S.card ∧ (prob μ = flatRatio S.card ↔ flatInside μ D S) := by
  obtain ⟨hl,he⟩ := finite_crossing μ D op hd h hs hm
  have hp := (flatRatio_bounds hm).1
  have hu : internal D μ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (internal_nonneg D μ) (internal_le D μ) 2
  have hb := mul_le_of_le_one_right hp.le hu
  refine ⟨hl.trans hb,?_,?_⟩
  · intro hh
    have hu' : internal D μ ^ 2 = 1 := by
      apply le_antisymm hu
      exact (mul_le_mul_iff_right₀ hp).mp (by
        rw [mul_one]
        exact hh.ge.trans hl)
    have hr : internal D μ = 1 := by
      have h0 : (internal D μ - 1) * (internal D μ + 1) = 0 := by linarith only [hu']
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right
        (ne_of_gt (by linarith only [internal_nonneg D μ])))
    refine ⟨hr,?_⟩
    have hu'' := he.mp (le_antisymm hl (hb.trans hh.ge))
    rwa [hr] at hu''
  rintro ⟨hr,hp'⟩
  rw [hr] at he
  have ht := he.mpr hp'
  simpa using ht

theorem flat_evolution (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hs : supportedInside μ D S) (hm : 2 ≤ S.card) (hu : flatInside μ D S) (n : ℕ) :
    internal D (op.iterate μ n) = leastMass (flatRatio S.card) n ∧
    ∀ x ∈ S, point (op.iterate μ n) x = internal D (op.iterate μ n) / S.card := by
  induction n with
  | zero =>
    rw [op.iterate_zero, hu.1, leastMass]
    exact ⟨rfl,hu.2⟩
  | succ n ih =>
    have hcur := supported_iterate μ D op hd h hs n
    have he := (finite_crossing _ D op hd h hcur hm).2.mpr ih.2
    rw [op.iterate_succ, internal_step _ D op hd h, he, leastMass]
    constructor
    · rw [ih.1]
    intro x hx
    rw [point_step _ D op hd h (hs.1 hx), ih.2 x hx, flatRatio]
    ring

end LinearRate.RankTwo
