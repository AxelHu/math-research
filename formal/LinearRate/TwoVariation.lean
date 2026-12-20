import LinearRate.TwoTail

/-! In rank two the internal event attains the total variation distance
between any two iterates and between each iterate and its limit. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory Filter Topology

variable {X : Type*} [Lattice X] [MeasurableSpace X]

def errors (μ ν : ProbabilityMeasure X) : Set ℝ :=
  (fun U : Set X => |(μ : Measure X).real U - (ν : Measure X).real U|) ''
    {U | MeasurableSet U}

variable [OrderTop X] (op : Operations X) (μ : ProbabilityMeasure X) (D : Dimension X)

theorem internal_between (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (n k : ℕ) :
    internal D (op.iterate μ n) - internal D (op.iterate μ (k+n)) =
      op.remaining μ n - op.remaining μ (k+n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k+1+n = k+n+1 by omega, op.iterate_succ, internal_step _ D op hd h]
    have hr := op.remaining_step μ (D.summable_crossing op μ hd) (k+n)
    change op.remaining μ (k+n) = prob (op.iterate μ (k+n)) + _ at hr
    linarith only [ih, hr]

include D in
theorem distance_between (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (n k : ℕ) :
    IsGreatest (errors (op.iterate μ n) (op.iterate μ (k+n)))
      (op.remaining μ n - op.remaining μ (k+n)) := by
  have hb (U : Set X) (i : ℕ) :
      |(op.iterate μ n : Measure X).real U - (op.iterate μ (i+n) : Measure X).real U| ≤
        op.remaining μ n - op.remaining μ (i+n) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show i+1+n = i+n+1 by omega]
      have hh := op.event_movement μ (i+n) U
      rw [abs_sub_comm] at hh
      have hr := op.remaining_step μ (D.summable_crossing op μ hd) (i+n)
      refine (abs_sub_le _ ((op.iterate μ (i+n) : Measure X).real U) _).trans ?_
      linarith only [ih, hh, hr]
  refine ⟨⟨interiorSet D, interior_measurable D hd, ?_⟩, ?_⟩
  · change |internal D (op.iterate μ n) - internal D (op.iterate μ (k+n))| = _
    rw [internal_between op μ D hd h]
    exact abs_of_nonneg ((abs_nonneg _).trans (hb (interiorSet D) k))
  rintro _ ⟨U, _, rfl⟩
  exact hb U k

theorem internal_limit (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {ν : ProbabilityMeasure X} {s : Finset X} (hν : ChainLimit op μ ν s) (n : ℕ) :
    internal D (op.iterate μ n) - internal D ν = op.remaining μ n := by
  have hu := hν.event n (interiorSet D)
  have hv : Tendsto (fun k => 2 * op.remaining μ k) atTop (𝓝 0) := by
    simpa using hν.rate.const_mul 2
  apply le_antisymm (le_trans (le_abs_self _) hu)
  have hz : op.remaining μ n - (internal D (op.iterate μ n) - internal D ν) ≤ 0 := by
    refine ge_of_tendsto hv ((eventually_ge_atTop n).mono ?_)
    intro k hk
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm n i]
    have he := hν.event (i+n) (interiorSet D)
    change |internal D (op.iterate μ (i+n)) - internal D ν| ≤ _ at he
    linarith only [(abs_le.mp he).1, internal_between op μ D hd h n i]
  exact sub_nonpos.mp hz

include D in
theorem distance_limit (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {ν : ProbabilityMeasure X} {s : Finset X} (hν : ChainLimit op μ ν s) (n : ℕ) :
    IsGreatest (errors (op.iterate μ n) ν) (op.remaining μ n) := by
  refine ⟨⟨interiorSet D, interior_measurable D hd, ?_⟩, ?_⟩
  · change |internal D (op.iterate μ n) - internal D ν| = _
    rw [internal_limit op μ D hd h hν, abs_of_nonneg (op.remaining_nonneg μ n)]
  rintro _ ⟨U, _, rfl⟩
  exact hν.event n U

theorem tail_internal (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (n : ℕ) :
    op.remaining μ n ≤ internal D (op.iterate μ n) := by
  obtain ⟨ν, _, hν, _⟩ := D.variation_limit op μ hd
  exact (internal_limit op μ D hd h hν n).symm.le.trans (sub_le_self _ (internal_nonneg D ν))

end LinearRate.RankTwo
