import JointCap.Frostman
import JointCap.GridDimension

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

/-- Strict block contraction gives the common density without choosing
disintegrations on the space of addresses. -/
theorem density_of_blocks (blocks : ∀ P ∈ K, Nonempty (Block μ K X P η T q v ρ))
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hη : 0 < η)
    (hK : IsCompact K) (hq : 1 < q) (hv : 0 ≤ v) (hρ : ρ < 1) :
    CommonDensity μ K X (η/2) q v (exp (v * T)) := by
  let D : Scheme μ K X η T q v ρ := ⟨fun P => Classical.choice (blocks P P.prop)⟩
  exact (D.potential_super hρ).common_density hX hμ hη hK hq hv

variable {a : Family V} {R H : ℝ} {B : Type*}

theorem grid_density (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (hx : a.Preserves X)
    (hc : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hX : ∀ x ∈ X, ‖x‖ ≤ R)
    (hH₀ : 0 ≤ H) (hH : ∀ i, a.duration i ≤ H)
    (hK : IsCompact K) (hq : 1 < q) (hv : 0 ≤ v) (hg : GridGaps a K R H q v B) :
    ∃ δ > 0, ∃ C > 0, CommonDensity μ K X δ q v C := by
  obtain ⟨δ, hδ, U, he⟩ := common_grid_moment ha hp hx hX hH₀ hH hK hq hv hg
  rw [Filter.eventually_pure] at he
  obtain ⟨σ, _, hσ', hb⟩ := he
  exact ⟨δ/2, half_pos hδ, _, exp_pos _, density_of_blocks hb hc hμ hδ hK hq hv hσ'⟩

theorem shannon_density (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (hx : a.Preserves X)
    (hc : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hX : ∀ x ∈ X, ‖x‖ ≤ R)
    (hH₀ : 0 ≤ H) (hH : ∀ i, a.duration i ≤ H)
    (hK : IsCompact K) (hv : 0 ≤ v) (hg : GridGaps a K R H 1 v B) :
    ∃ δ > 0, ∀ᶠ α : ℝ in 𝓝[>] 0, ∃ C > 0, CommonDensity μ K X δ (1 + α) v C := by
  obtain ⟨δ, hδ, U, he⟩ := common_shannon_tilt ha hp hx hX hH₀ hH hK hv hg
  rw [Filter.eventually_map] at he
  refine ⟨δ/2, half_pos hδ, ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with α hα hpos
  obtain ⟨σ, _, hσ', hb⟩ := hα
  exact ⟨_, exp_pos _, density_of_blocks hb hc hμ hδ hK (lt_add_of_pos_right _ hpos) hv hσ'⟩

variable [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Every strict subthreshold of the pointwise upper order-q grid dimensions
has a single equivalent density with finite negative (q−1)-moment. -/
theorem upper_grid_density (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hx : a.Preserves X)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hq : 1 < q) (hv : 0 ≤ v)
    (hd : ∀ P ∈ K, (v : EReal) < gridUpperDimension μ P q) :
    ∃ δ > 0, ∃ C > 0, CommonDensity μ K X δ q v C := by
  obtain ⟨_, _, _, hb, hH₀, hH, hg⟩ :=
    gridGaps_of_upper ha hp ht hK hne hX hμ (zero_le_one.trans hq.le) hd
  exact grid_density ha hp hx hX hμ hb hH₀ hH hK hq hv hg

/-- A strict Shannon gap allows all sufficiently small positive exponents,
with one neighborhood independent of the exponent. -/
theorem upper_shannon_density (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hx : a.Preserves X)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hv : 0 ≤ v) (hd : ∀ P ∈ K, (v : EReal) < gridUpperDimension μ P 1) :
    ∃ δ > 0, ∀ᶠ α : ℝ in 𝓝[>] 0, ∃ C > 0, CommonDensity μ K X δ (1 + α) v C := by
  obtain ⟨_, _, _, hb, hH₀, hH, hg⟩ :=
    gridGaps_of_upper ha hp ht hK hne hX hμ zero_le_one hd
  exact shannon_density ha hp hx hX hμ hb hH₀ hH hK hv hg
end JointCap
