import JointCap.GridAssignments

/-! A mixed-radius bound controls actual image entropy, uniformly over
observations that are continuous and have the prescribed error on X. -/

noncomputable section

open MeasureTheory Real Filter Topology
open scoped Classical

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace V] [MeasurableSpace Y]
  {μ : Measure V} {K : Set (V →L[ℝ] Y)} {P : V →L[ℝ] Y}
  {X : Set V} {F : V → Y} {q v C δ : ℝ}

def imageGridEntropy (μ : Measure V) (F : V → Y) (q n : ℝ) : ℝ :=
  lawRenyi (cellProbability (μ.map F) (imageGrid Y n)) q

def gridLowerDimension (μ : Measure V) (F : V → Y) (q : ℝ) : EReal :=
  liminf (fun n : ℝ => ((imageGridEntropy μ F q n / n : ℝ) : EReal)) atTop

theorem imageGridEntropy_linear (μ : Measure V) (P : V →L[ℝ] Y) (q n : ℝ) :
    imageGridEntropy μ P q n = projectedGridEntropy μ P q n := rfl

theorem gridLower_le_upper (μ : Measure V) (P : V →L[ℝ] Y) (q : ℝ) :
    gridLowerDimension μ P q ≤ gridUpperDimension μ P q := by
  unfold gridLowerDimension gridUpperDimension
  simp only [imageGridEntropy_linear]
  exact liminf_le_limsup

variable [BorelSpace V] [BorelSpace Y]

theorem Strong.grid_moment (h : Strong μ K X δ q v C)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hP : P ∈ K) (hF : Near X P F δ)
    (n : ℝ) :
    let m := cellProbability (μ.map F) (imageGrid Y n)
    ∑ z ∈ occupiedLabels m, normalizedMoment q v n (m z) ≤ C := by
  let m := cellProbability (μ.map F) (imageGrid Y n)
  let s := occupiedLabels m
  choose A ha using grid_assignment hX.isClosed.measurableSet hμ hP hF n
  have hd : Set.PairwiseDisjoint (↑s) (fun z => (A z).part.piece) := by
    intro z _ w _ hne
    change Disjoint (A z).part.piece (A w).part.piece
    rw [(ha z).1, (ha w).1]
    exact Set.disjoint_left.mpr fun _ hz hw => hne (Eq.trans (Eq.symm hz.2) hw.2)
  refine (Finset.sum_le_sum ?_).trans (h _ s A hd)
  intro z _
  rw [Assignment.moment, Part.moment, (ha z).1, (ha z).2,
    (gridPiece_measure hX.isClosed.measurableSet hμ hF.cont n z).2]

variable [IsProbabilityMeasure μ]

theorem Strong.grid_entropy (h : Strong μ K X δ q v C)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hP : P ∈ K) (hF : Near X P F δ)
    (hq : 1 < q) (n : ℝ) :
    v * n - log C / (q - 1) ≤ imageGridEntropy μ F q n :=
  (image_histogram hX hμ hF.cont n).entropy_of_moment hq (h.grid_moment hX hμ hP hF n)

theorem Strong.shannon_entropy (h : Strong μ K X δ q v C)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hP : P ∈ K) (hF : Near X P F δ)
    (hq : 1 < q) (n : ℝ) :
    v * n - log C / (q - 1) ≤ imageGridEntropy μ F 1 n :=
  (h.grid_entropy hX hμ hP hF hq n).trans ((image_histogram hX hμ hF.cont n).le_shannon hq)

theorem Strong.grid_lower (h : Strong μ K X δ q v C)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hP : P ∈ K) (hF : Near X P F δ)
    (hq : 1 < q) : (v : EReal) ≤ gridLowerDimension μ F q :=
  liminf_of_linear_bound (f := imageGridEntropy μ F q) (log C / (q - 1))
    (fun n _ => h.grid_entropy hX hμ hP hF hq n)

theorem Strong.shannon_lower (h : Strong μ K X δ q v C)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hP : P ∈ K) (hF : Near X P F δ)
    (hq : 1 < q) : (v : EReal) ≤ gridLowerDimension μ F 1 :=
  liminf_of_linear_bound (f := imageGridEntropy μ F 1) (log C / (q - 1))
    (fun n _ => h.shannon_entropy hX hμ hP hF hq n)

end JointCap
