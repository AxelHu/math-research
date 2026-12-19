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

/-- Below the cost of an expired layer plus a surviving layer, every
assignment must have a common time. A single induction handles both cases. -/
def LayerCondition (s : Finset ι) (A : ι → Part X P η) (T q v ρ C : ℝ) : Prop :=
  exp ((q - 1) * (v * T)) + ρ * C ≤ C ∨ Part.sameTime s A

def UniformBound (ι : Type*) (μ : Measure V) (K : Set (V →L[ℝ] Y)) (X : Set V)
    (η T q v ρ C u : ℝ) : Prop :=
  ∀ P ∈ K, ∀ (s : Finset ι) (A : ι → Part X P η),
    Set.PairwiseDisjoint (↑s) (fun j => (A j).piece) →
    (∀ j ∈ s, (A j).time ≤ u) →
    LayerCondition s A T q v ρ C →
    ∑ j ∈ s, (A j).moment μ q v ≤ C

variable [BorelSpace V] {u : ℝ}

/-- The unfinished part of a single layer. Times can differ from tube to tube. -/
theorem Block.continuation (B : Block μ K X P η T q v ρ) (hP : P ∈ K)
    (hX : MeasurableSet X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hη : 0 ≤ η)
    (hq : 1 < q) (hC : 0 ≤ C) (ih : UniformBound ι μ K X η T q v ρ C u)
    {s z : Finset ι} {A : ι → Part X P η} (hz : z ⊆ s)
    (hd : Set.PairwiseDisjoint (↑s) (fun j => (A j).piece))
    (ht : ∀ j ∈ s, (A j).time ≤ u + 1)
    (hl : LayerCondition s A T q v ρ C) (hlate : ∀ j ∈ z, T ≤ (A j).time) :
    ∑ j ∈ z, (A j).moment μ q v ≤ ρ * C := by
  have next (i : B.family.I) : ∑ j ∈ z, (B.descend hX hη i (A j)).moment μ q v ≤ C := by
    refine ih _ (B.valid.stable i P hP) z (fun j => B.descend hX hη i (A j)) ?_ ?_ ?_
    · intro j hj k hk hjk
      exact Part.pre_disjoint (hd (hz hj) (hz hk) hjk) i
    · intro j hj
      change (A j).time - B.family.duration i ≤ u
      linarith only [ht j (hz hj), (B.duration i).1]
    · rcases hl with h | h
      · exact Or.inl h
      · right
        intro j hj k hk
        exact congrArg (fun t => t - B.family.duration i) (h j (hz hj) k (hz hk))
  calc
    _ ≤ ∑ j ∈ z, ∑ i, B.factor i * (B.descend hX hη i (A j)).moment μ q v :=
      Finset.sum_le_sum fun j hj => B.reduce hX hμ hη hq (A j) (hlate j hj)
    _ ≤ ∑ i, B.factor i * C := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (next i) (B.factor_pos i).le
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right B.sum_factor hC

variable [IsProbabilityMeasure μ]

theorem layer_step (blocks : ∀ P ∈ K, Nonempty (Block μ K X P η T q v ρ))
    (hX : MeasurableSet X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hη : 0 ≤ η)
    (hq : 1 < q) (hv : 0 ≤ v) (hρ : ρ ≤ 1) (hC : exp ((q - 1) * (v * T)) ≤ C)
    (ih : UniformBound ι μ K X η T q v ρ C u) :
    UniformBound ι μ K X η T q v ρ C (u + 1) := by
  intro P hP s A hd ht hl
  by_cases h : ∀ i ∈ s, (A i).time ≤ T
  · exact (Part.terminal hq hv hd h).trans hC
  have hC' := (exp_pos _).le.trans hC
  obtain ⟨B⟩ := blocks P hP
  let early (i : ι) := (A i).time ≤ T
  have hend : ∑ i ∈ s.filter early, (A i).moment μ q v ≤ C - ρ * C := by
    rcases hl with hsum | hs
    · refine le_trans (Part.terminal hq hv ?_ (fun i hi => (Finset.mem_filter.mp hi).2))
        (le_sub_iff_add_le.mpr hsum)
      intro i hi j hj hij
      exact hd (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hij
    · have hempty : s.filter early = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro j hj
        obtain ⟨hj', hjt⟩ := Finset.mem_filter.mp hj
        apply h
        intro i hi
        exact (hs i hi j hj').le.trans hjt
      rw [hempty, Finset.sum_empty]
      exact sub_nonneg.mpr (mul_le_of_le_one_left hC' hρ)
  have hrest := B.continuation hP hX hμ hη hq hC' ih
    (Finset.filter_subset (fun i => ¬early i) s) hd ht hl
    (fun i hi => le_of_not_ge (Finset.mem_filter.mp hi).2)
  rw [← Finset.sum_filter_add_sum_filter_not s early]
  exact (add_le_add hend hrest).trans_eq (sub_add_cancel _ _)

end JointCap
