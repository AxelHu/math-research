import JointCap.GridSmallData

/-! Local charge data for the reverse partition estimate. Different
observations are allowed different finite blocks, radii and times. -/

noncomputable section

open MeasureTheory

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace V]

def SmallLocalCharges (μ : Measure V) (K : Set (V →L[ℝ] Y)) (X : Set V)
    (q v : ℝ) : Prop :=
  ∀ P ∈ K, ∃ c : Family V, c.Valid μ K ∧ c.Preserves X ∧ (∀ i, 0 < c.p i) ∧
    ∃ R > 0, (∀ x ∈ X, ‖x‖ ≤ R) ∧ ∃ n ≥ (1 : ℝ), (∀ i, n ≤ c.duration i) ∧
      ∃ d : c.I → ℝ, Admissible c P R n d ∧ 1 ≤ blockMoment c d q v

def SmallLocalCriterion (μ : Measure V) (K : Set (V →L[ℝ] Y)) (X : Set V)
    (q : ℝ) : Prop :=
  ∀ v ≥ (0 : ℝ), SmallLocalCharges μ K X q v →
    ∃ δ > 0, ∃ T : ℝ, SmallPartitions μ K X δ q v T

end JointCap
