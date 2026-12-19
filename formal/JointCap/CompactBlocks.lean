import JointCap.Block

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical

variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {X : Set V} {P : V →L[ℝ] Y} {η T q v ρ C : ℝ} {ι : Type*}

/-! A compactness argument selects uniform block bounds. The parameter filter
supports both a single prescribed order and every order close enough to one. -/

theorem Block.relax {Q : V →L[ℝ] Y} {δ U σ : ℝ}
    (h : Nonempty (Block μ K X P η T q v ρ))
    (hd : δ + dist Q P ≤ η) (ht : T ≤ U) (hρ : ρ ≤ σ) :
    Nonempty (Block μ K X Q δ U q v σ) := by
  obtain ⟨B⟩ := h
  refine ⟨⟨B.family, B.costs, B.valid, B.positive, B.preserves, ?_, B.cost_pos,
    B.budget.trans hρ, ?_⟩⟩
  · exact fun i => ⟨(B.duration i).1, (B.duration i).2.trans ht⟩
  · intro F y r hf hr
    exact B.capacity _ _ _ (hf.relax hd) (hr.trans (exp_le_exp.mpr (neg_le_neg ht)))

def LocalBlocks (μ : Measure V) (K : Set (V →L[ℝ] Y)) (X : Set V)
    (P : V →L[ℝ] Y) (v : ℝ) (L : Filter ℝ) : Prop :=
  ∃ η > 0, ∃ T : ℝ, ∀ᶠ q in L, ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
    Nonempty (Block μ K X P η T q v ρ)

def CommonBlocks (μ : Measure V) (K : Set (V →L[ℝ] Y)) (X : Set V)
    (v : ℝ) (L : Filter ℝ) (S : Set (V →L[ℝ] Y)) : Prop :=
  ∃ η > 0, ∃ T : ℝ, ∀ᶠ q in L, ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ P ∈ S, Nonempty (Block μ K X P η T q v ρ)

variable {L : Filter ℝ}

theorem compact_blocks (hK : IsCompact K) (h : ∀ P ∈ K, LocalBlocks μ K X P v L) :
    CommonBlocks μ K X v L K := by
  refine hK.induction_on (p := CommonBlocks μ K X v L) ?_ ?_ ?_ ?_
  · refine ⟨1, zero_lt_one, 1, Eventually.of_forall ?_⟩
    intro q
    exact ⟨0, le_rfl, zero_lt_one, fun _ hP => False.elim hP⟩
  · rintro S S' hs ⟨δ, hδ, U, hu⟩
    refine ⟨δ, hδ, U, ?_⟩
    filter_upwards [hu] with q hq
    obtain ⟨σ, hσ, hσ', hb⟩ := hq
    exact ⟨σ, hσ, hσ', fun P hp => hb P (hs hp)⟩
  · rintro S S' ⟨δ, hδ, U, hu⟩ ⟨ε, hε, T, ht⟩
    refine ⟨min δ ε, lt_min hδ hε, max U T, ?_⟩
    filter_upwards [hu, ht] with q hq hq'
    obtain ⟨a, ha, ha', hb⟩ := hq
    obtain ⟨b, _, hb', hc⟩ := hq'
    refine ⟨max a b, ha.trans (le_max_left _ _), max_lt ha' hb', ?_⟩
    intro P hp
    rcases hp with hp | hp
    · exact Block.relax (hb P hp) (by simp)
        (le_max_left _ _) (le_max_left _ _)
    · exact Block.relax (hc P hp) (by simp)
        (le_max_right _ _) (le_max_right _ _)
  · intro P hp
    obtain ⟨δ, hδ, U, hu⟩ := h P hp
    refine ⟨Metric.ball P (δ / 2), mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds P (half_pos hδ)), δ / 2, half_pos hδ, U, ?_⟩
    filter_upwards [hu] with q hq
    obtain ⟨σ, hσ, hσ', hb⟩ := hq
    refine ⟨σ, hσ, hσ', ?_⟩
    intro Q hQ
    apply Block.relax hb _ le_rfl le_rfl
    exact (add_le_add le_rfl (Metric.mem_ball.mp hQ).le).trans_eq (add_halves δ)

omit [MeasurableSpace V] in
theorem roots_exist (hK : IsCompact K) (hη : 0 < η) :
    ∃ s : Finset (V →L[ℝ] Y), (∀ P ∈ s, P ∈ K) ∧
      ∀ P ∈ K, ∃ Q ∈ s, dist P Q < η := by
  obtain ⟨s, hs, hf, hcov⟩ := hK.elim_finite_subcover_image
    (b := K) (c := fun Q => Metric.ball Q η) (fun _ _ => Metric.isOpen_ball)
    (fun P hp => Set.mem_biUnion hp (Metric.mem_ball_self hη))
  refine ⟨hf.toFinset, fun _ hp => hs (hf.mem_toFinset.mp hp), ?_⟩
  intro P hp
  obtain ⟨Q, hQ, hd⟩ := Set.mem_iUnion₂.mp (hcov hp)
  exact ⟨Q, hf.mem_toFinset.mpr hQ, Metric.mem_ball.mp hd⟩

end JointCap
