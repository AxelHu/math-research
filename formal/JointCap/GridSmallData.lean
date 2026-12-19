import JointCap.GridSpectrum

/-! Equal-time partitions for orders below one. Empty cells contribute
zero, including at order zero. -/

noncomputable section

open Real MeasureTheory

namespace JointCap

def positivePower (q m : ℝ) : ℝ :=
  if m = 0 then 0 else m ^ q

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace V]

def SmallPartitions (μ : Measure V) (K : Set (V →L[ℝ] Y)) (X : Set V)
    (δ q v T : ℝ) : Prop :=
  ∀ P ∈ K, ∀ (ι : Type) (s : Finset ι) (A : ι → Part X P δ) (t : ℝ),
    Set.PairwiseDisjoint (↑s) (fun j => (A j).piece) →
    (∑ j ∈ s, μ.real (A j).piece) = 1 →
    (∀ j ∈ s, (A j).time = t) →
    1 ≤ (∑ j ∈ s, positivePower q (μ.real (A j).piece)) * exp ((1 - q) * (v * (T - t)))

end JointCap
