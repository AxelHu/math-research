import JointCap.GridDimension
import JointCap.Strong

/-! Mixed-radius estimates from pointwise upper dimensions. -/

noncomputable section

open MeasureTheory Filter Topology

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure V} [IsProbabilityMeasure μ] {K : Set (V →L[ℝ] Y)}
  {X : Set V} {a : Family V} {q v : ℝ}

theorem upper_grid_strong (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hx : a.Preserves X)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hq : 1 < q) (hv : 0 ≤ v)
    (hd : ∀ P ∈ K, (v : EReal) < gridUpperDimension μ P q) :
    ∃ δ > 0, ∃ C > 0, Strong μ K X δ q v C := by
  obtain ⟨_, _, _, hb, hH₀, hH, hg⟩ :=
    gridGaps_of_upper ha hp ht hK hne hX hμ (zero_le_one.trans hq.le) hd
  exact grid_strong ha hp hx hX.isClosed.measurableSet hμ hb hH₀ hH hK hq hv hg

theorem upper_shannon_strong (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hx : a.Preserves X)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hv : 0 ≤ v) (hd : ∀ P ∈ K, (v : EReal) < gridUpperDimension μ P 1) :
    ∃ δ > 0, ∀ᶠ α : ℝ in 𝓝[>] 0, ∃ C > 0, Strong μ K X δ (1 + α) v C := by
  obtain ⟨_, _, _, hb, hH₀, hH, hg⟩ :=
    gridGaps_of_upper ha hp ht hK hne hX hμ zero_le_one hd
  exact shannon_strong ha hp hx hX.isClosed.measurableSet hμ hb hH₀ hH hK hv hg

end JointCap
