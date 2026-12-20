import LinearRate.StripLimit
import ChainDynamics.Limit

/-! Exact variation distances along the entire strip orbit. A single
measurable event attains the supremum simultaneously for all times. -/

noncomputable section

namespace LinearRate.Strip

open AnalyticSpectrum.Uncross MeasureTheory Filter Topology Finset

variable {d : ℕ} (h : 2 ≤ d)

def active (d : ℕ) : Set (X d) := ⋃ i : Fin (d/2), ({a d i} ∪ {b d i})

def errors (μ ν : ProbabilityMeasure (X d)) : Set ℝ :=
  (fun U : Set (X d) => |(μ : Measure (X d)).real U - (ν : Measure (X d)).real U|) ''
    {U | MeasurableSet U}

theorem active_measurable (d : ℕ) : MeasurableSet (active d) :=
  Set.Countable.measurableSet (Set.to_countable _)

theorem active_mass (n : ℕ) :
    (law h n : Measure (X d)).real (active d) = (op d).remaining (start h) n := by
  let f := fun i : Fin (d/2) => ({a d i} ∪ {b d i} : Set (X d))
  have hd (i j : Fin (d/2)) (hne : i ≠ j) : Disjoint (f i) (f j) := by
    apply Set.disjoint_left.mpr
    intro x hi hj
    simp only [f, Set.mem_union, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with he | he
    · exact hne (a_injective d he)
    · exact ab d i j he
    · exact ab d j i he.symm
    exact hne (b_injective d he)
  have hm (i : Fin (d/2)) : MeasurableSet (f i) :=
    (measurableSet_singleton _).union (measurableSet_singleton _)
  have he (i : Fin (d/2)) : (law h n : Measure (X d)).real (f i) = 2 * middle d n := by
    have hh : Disjoint ({a d i} : Set (X d)) {b d i} := by simp [ab d i i]
    unfold f
    rw [measureReal_union hh (measurableSet_singleton _)]
    change mass d (law h n) (a d i) + mass d (law h n) (b d i) = _
    rw [law_mass h n (i := i) (Or.inl rfl), law_mass h n (i := i) (Or.inr rfl), two_mul]
  change (law h n : Measure (X d)).real (⋃ i, f i) = _
  rw [measureReal_iUnion_fintype (fun i j => hd i j) hm, remaining_exact]
  simp_rw [he]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold count
  push_cast
  ring

theorem distance_between (n k : ℕ) :
    IsGreatest (errors (law h n) (law h (k+n)))
      ((op d).remaining (start h) n - (op d).remaining (start h) (k+n)) := by
  have hb (U : Set (X d)) (i : ℕ) :
      |(law h n : Measure (X d)).real U - (law h (i+n) : Measure (X d)).real U| ≤
        (op d).remaining (start h) n - (op d).remaining (start h) (i+n) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show i+1+n = i+n+1 by omega]
      have hh := (op d).event_movement (start h) (i+n) U
      change |(law h (i+n+1) : Measure (X d)).real U -
        (law h (i+n) : Measure (X d)).real U| ≤ _ at hh
      rw [abs_sub_comm] at hh
      have hr := (op d).remaining_step (start h)
        ((dimension d).summable_crossing (op d) (start h) (hd d)) (i+n)
      refine (abs_sub_le _ ((law h (i+n) : Measure (X d)).real U) _).trans ?_
      linarith only [ih, hh, hr]
  refine ⟨⟨active d, active_measurable d, ?_⟩, ?_⟩
  · dsimp only
    rw [active_mass, active_mass]
    exact abs_of_nonneg ((abs_nonneg _).trans (hb (active d) k))
  rintro _ ⟨U, _, rfl⟩
  exact hb U k

theorem distance_step (n : ℕ) :
    IsGreatest (errors (law h n) (law h (n+1))) ((op d).crossingProbability (start h) n) := by
  have hb := distance_between h n 1
  rw [Nat.add_comm 1 n, (op d).remaining_step (start h)
    ((dimension d).summable_crossing (op d) (start h) (hd d)) n] at hb
  simpa using hb

theorem distance_limit {ν : ProbabilityMeasure (X d)} {s : Finset (X d)}
    (hν : ChainLimit (op d) (start h) ν s) (n : ℕ) :
    IsGreatest (errors (law h n) ν) ((op d).remaining (start h) n) := by
  have hz : (ν : Measure (X d)).real (active d) = 0 := by
    refine le_antisymm ?_ ENNReal.toReal_nonneg
    have ht : Tendsto (fun i => 2 * (op d).remaining (start h) i) atTop (𝓝 0) := by
      simpa using hν.rate.const_mul 2
    apply ge_of_tendsto' ht
    intro i
    have he := hν.event i (active d)
    change |(law h i : Measure (X d)).real (active d) -
      (ν : Measure (X d)).real (active d)| ≤ _ at he
    rw [active_mass] at he
    linarith only [(abs_le.mp he).1]
  refine ⟨⟨active d, active_measurable d, ?_⟩, ?_⟩
  · dsimp only
    rw [active_mass, hz, sub_zero, abs_of_nonneg ((op d).remaining_nonneg (start h) n)]
  rintro _ ⟨U, _, rfl⟩
  exact hν.event n U

end LinearRate.Strip
