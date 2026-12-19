import JointCap.LayerMoment
import JointCap.GridBlocks

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical

variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {X : Set V} {P : V →L[ℝ] Y} {η T q v ρ C : ℝ} {ι : Type*}

/-- Each tube may use its own map and perturbation. A root is chosen only once,
before the recursive estimates. -/
structure Assignment (X : Set V) (K : Set (V →L[ℝ] Y)) (δ : ℝ) where
  reference : V →L[ℝ] Y
  member : reference ∈ K
  part : Part X reference δ

namespace Assignment

variable {δ : ℝ}

def moment (μ : Measure V) (q v : ℝ) (A : Assignment X K δ) :=
  A.part.moment μ q v

theorem moment_nonneg (A : Assignment X K δ) : 0 ≤ A.moment μ q v :=
  A.part.moment_nonneg

/-- Outside the validity range of the root we discard the assigned piece.
Keeping the original time also preserves a common radius. -/
def atRoot (A : Assignment X K δ) (P : V →L[ℝ] Y) (hη : 0 ≤ η) : Part X P η :=
  if h : δ + dist A.reference P ≤ η then
    ⟨A.part.piece, A.part.readout, A.part.center, A.part.time,
      A.part.measurable, A.part.near.relax h, A.part.inside⟩
  else
    ⟨∅, P, 0, A.part.time, MeasurableSet.empty,
      (near_linear X P).relax (by simpa using hη), Set.empty_subset _⟩

theorem atRoot_time (A : Assignment X K δ) (hη : 0 ≤ η) :
    (A.atRoot P hη).time = A.part.time := by
  unfold atRoot
  split <;> rfl

theorem atRoot_subset (A : Assignment X K δ) (hη : 0 ≤ η) :
    (A.atRoot P hη).piece ⊆ A.part.piece := by
  unfold atRoot
  split
  · exact Set.Subset.rfl
  · exact Set.empty_subset _

theorem root_sum (A : Assignment X K δ) (hη : 0 ≤ η)
    {u : Finset (V →L[ℝ] Y)}
    (hu : ∀ P ∈ K, ∃ Q ∈ u, dist P Q < η - δ) :
    A.moment μ q v ≤ ∑ Q ∈ u, (A.atRoot Q hη).moment μ q v := by
  obtain ⟨Q, hQ, hd⟩ := hu _ A.member
  have he : (A.atRoot Q hη).moment μ q v = A.moment μ q v := by
    rw [atRoot, dif_pos (show δ + dist A.reference Q ≤ η by linarith)]
    rfl
  rw [← he]
  exact Finset.single_le_sum (f := fun P => (A.atRoot P hη).moment μ q v)
    (fun _ _ => Part.moment_nonneg _) hQ

end Assignment

variable [BorelSpace V] [IsProbabilityMeasure μ]

theorem finite_roots (blocks : ∀ P ∈ K, Nonempty (Block μ K X P η T q v ρ))
    (hX : MeasurableSet X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hη : 0 ≤ η)
    (hq : 1 < q) (hv : 0 ≤ v) (hρ : ρ ≤ 1) (hC : exp ((q - 1) * (v * T)) ≤ C)
    {δ : ℝ} {u : Finset (V →L[ℝ] Y)} (hu : ∀ Q ∈ u, Q ∈ K)
    (hnet : ∀ P ∈ K, ∃ Q ∈ u, dist P Q < η - δ)
    {s : Finset ι} {A : ι → Assignment X K δ}
    (hd : Set.PairwiseDisjoint (↑s) (fun j => (A j).part.piece))
    (hl : exp ((q - 1) * (v * T)) + ρ * C ≤ C ∨
      ∀ i ∈ s, ∀ j ∈ s, (A i).part.time = (A j).part.time) :
    ∑ j ∈ s, (A j).moment μ q v ≤ u.card * C := by
  calc
    _ ≤ ∑ j ∈ s, ∑ Q ∈ u, ((A j).atRoot Q hη).moment μ q v :=
      Finset.sum_le_sum fun j _ => (A j).root_sum hη hnet
    _ ≤ ∑ _ ∈ u, C := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro Q hQ
      apply finite_layers blocks hX hμ hη hq hv hρ hC (hu Q hQ)
        (s := s) (A := fun j => (A j).atRoot Q hη)
      · intro i hi j hj hij
        exact (hd hi hj hij).mono ((A i).atRoot_subset hη) ((A j).atRoot_subset hη)
      · exact hl.imp_right (fun h i hi j hj => by simpa only [Assignment.atRoot_time] using
          (h i hi j hj))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end JointCap
