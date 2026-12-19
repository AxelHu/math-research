import JointCap.GridSmallLocal
import JointCap.CompactBlocks

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical

variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {X : Set V} {η T q v ρ : ℝ}

variable {P : V →L[ℝ] Y}

/-- For small orders the lower bound on the sum of the factors replaces
the upper bound used at large orders. Retain the same block geometry. -/
def SurplusBlock (μ : Measure V) (K : Set (V →L[ℝ] Y)) (X : Set V)
    (P : V →L[ℝ] Y) (η T q v : ℝ) : Prop :=
  ∃ ρ : ℝ, ∃ B : Block μ K X P η T q v ρ, 1 ≤ blockMoment B.family B.costs q v

theorem SurplusBlock.relax {Q : V →L[ℝ] Y} {δ U : ℝ}
    (h : SurplusBlock μ K X P η T q v) (hd : δ + dist Q P ≤ η) (ht : T ≤ U) :
    SurplusBlock μ K X Q δ U q v := by
  obtain ⟨b, B, hb⟩ := h
  refine ⟨b, ⟨B.family, B.costs, B.valid, B.positive, B.preserves, ?_, B.cost_pos,
    B.budget, ?_⟩, hb⟩
  · exact fun i => ⟨(B.duration i).1, (B.duration i).2.trans ht⟩
  · intro F y r hf hr
    exact B.capacity _ _ _ (hf.relax hd) (hr.trans (exp_le_exp.mpr (neg_le_neg ht)))

theorem SmallLocalCharges.blocks (h : SmallLocalCharges μ K X q v) (hK : IsCompact K) :
    ∃ δ > 0, ∃ T : ℝ, ∀ P ∈ K, SurplusBlock μ K X P δ T q v := by
  refine hK.induction_on (p := fun S => ∃ δ > 0, ∃ U : ℝ,
    ∀ P ∈ S, SurplusBlock μ K X P δ U q v) ?_ ?_ ?_ ?_
  · exact ⟨1, zero_lt_one, 1, fun _ hp => False.elim hp⟩
  · rintro S S' hs ⟨δ, hδ, U, hu⟩
    exact ⟨δ, hδ, U, fun P hp => hu P (hs hp)⟩
  · rintro S S' ⟨δ, hδ, U, hu⟩ ⟨ε, hε, T, ht⟩
    refine ⟨min δ ε, lt_min hδ hε, max U T, ?_⟩
    intro P hp
    rcases hp with hp | hp
    · exact (hu P hp).relax (by simp) (le_max_left _ _)
    · exact (ht P hp).relax (by simp) (le_max_right _ _)
  · intro P hp
    obtain ⟨a, ha, hx, hpos, R, _, hR, n, hn, hd, c, hc, hb⟩ := h P hp
    have hnb : (Set.range a.duration).Finite := Set.finite_range _
    obtain ⟨T, hT⟩ := hnb.bddAbove
    have hblock : SurplusBlock μ K X P (exp (-n)) (max n T) q v := by
      refine ⟨_, ⟨a, c, ha, hpos, hx, ?_, hc.pos, le_rfl, ?_⟩, hb⟩
      · exact fun i => ⟨hn.trans (hd i),
          (hT (Set.mem_range_self i)).trans (le_max_right _ _)⟩
      · intro F y r hf hr
        exact charge hc hf (hr.trans (exp_le_exp.mpr (neg_le_neg (le_max_left n T))))
          hR ha.contract hd
    let δ := exp (-n)
    have hδ : 0 < δ := exp_pos _
    refine ⟨Metric.ball P (δ / 2), mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds P (half_pos hδ)), δ / 2, half_pos hδ, max n T, ?_⟩
    intro Q hQ
    exact hblock.relax ((add_le_add le_rfl (Metric.mem_ball.mp hQ).le).trans_eq
      (add_halves δ)) le_rfl

end JointCap
