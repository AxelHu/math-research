import JointCap.SmallStep

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical

variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {X : Set V} {η T q v ρ : ℝ}

variable [BorelSpace V] [IsProbabilityMeasure μ]

/-- Descend with the same real time in each partition. Different children
have different times, but every descent shortens time by at least one. -/
theorem small_partitions_of_blocks
    (hb : ∀ P ∈ K, SurplusBlock μ K X P η T q v)
    (hX : MeasurableSet X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hη : 0 ≤ η)
    (h₀ : 0 ≤ q) (hq : q < 1) (hv : 0 ≤ v) :
    SmallPartitions μ K X η q v T := by
  intro P hP ι s A t hd hs he
  obtain ⟨n, hn⟩ := exists_nat_gt (t - T)
  induction n generalizing P A t with
  | zero =>
    rw [Nat.cast_zero] at hn
    exact small_terminal s A hq hv hs (sub_neg.mp hn).le
  | succ n ih =>
    rcases le_total t T with ht | ht
    · exact small_terminal s A hq hv hs ht
    obtain ⟨_, B, hB⟩ := hb P hP
    refine B.reverse_step hB hμ h₀ hq s A ht he ?_
    intro i
    have htime : t - B.family.duration i - T < (n : ℝ) := by
      rw [Nat.cast_succ] at hn
      linarith only [hn, (B.duration i).1]
    refine ih _ (B.valid.stable i P hP) (fun j => B.descend hX hη i (A j))
      (t - B.family.duration i) ?_ ?_ ?_ htime
    · exact fun _ hj _ hl hne => Part.pre_disjoint (hd hj hl hne) i
    · exact Part.pre_total s A B.valid B.positive hX hμ hd hs i
    · exact fun j hj => congrArg (fun u => u - B.family.duration i) (he j hj)

/-- From pointwise block charges to a common small-order bound for every
equal-width partition, allowing a different perturbation on each piece. -/
theorem small_local_criterion (hK : IsCompact K) (hX : MeasurableSet X)
    (hμ : ∀ᵐ x ∂μ, x ∈ X) (h₀ : 0 ≤ q) (hq : q < 1) :
    SmallLocalCriterion μ K X q := by
  intro v hv h
  obtain ⟨δ, hδ, U, hb⟩ := h.blocks hK
  exact ⟨δ, hδ, U, small_partitions_of_blocks hb hX hμ hδ.le h₀ hq hv⟩

end JointCap
