import JointCap.Roots

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical

variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {X : Set V} {P : V →L[ℝ] Y} {η T q v ρ C : ℝ} {ι : Type*}

/-- A strong estimate for disjoint assignments to arbitrary tubes, allowing
different observations, centers, times and Lipschitz errors. -/
def Strong (μ : Measure V) (K : Set (V →L[ℝ] Y)) (X : Set V) (δ q v C : ℝ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (A : ι → Assignment X K δ),
    Set.PairwiseDisjoint (↑s) (fun j => (A j).part.piece) →
    ∑ i ∈ s, (A i).moment μ q v ≤ C

/-- The nonnegative series is actually summable, including on an
uncountable index set. Thus the bound is not a convention for divergence. -/
theorem Strong.series {δ : ℝ} (h : Strong μ K X δ q v C)
    {I : Type} {A : I → Assignment X K δ}
    (hd : Pairwise fun i j => Disjoint (A i).part.piece (A j).part.piece) :
    Summable (fun i => (A i).moment μ q v) ∧
    ∑' i, (A i).moment μ q v ≤ C := by
  have hf : 0 ≤ (fun i => (A i).moment μ q v) := fun i => (A i).moment_nonneg
  have hfin (s : Finset I) : ∑ j ∈ s, (A j).moment μ q v ≤ C :=
    h I s A (fun _ _ _ _ hij => hd hij)
  exact ⟨summable_of_sum_le hf hfin, Real.tsum_le_of_sum_le hf hfin⟩

variable [BorelSpace V] [IsProbabilityMeasure μ]

theorem strong_of_blocks (blocks : ∀ P ∈ K, Nonempty (Block μ K X P η T q v ρ))
    (hX : MeasurableSet X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hη : 0 < η)
    (hK : IsCompact K) (hq : 1 < q) (hv : 0 ≤ v) (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) :
    ∃ C > 0, Strong μ K X (η / 2) q v C := by
  obtain ⟨u, hu, hnet⟩ := roots_exist hK (sub_pos.mpr (half_lt_self hη))
  let c := exp ((q - 1) * (v * T)) / (1 - ρ)
  have hpos := sub_pos.mpr hρ
  have h₁ : exp ((q - 1) * (v * T)) ≤ c :=
    (le_div_iff₀ hpos).mpr (mul_le_of_le_one_right (exp_pos _).le (sub_le_self _ hρ₀))
  have h₂ : exp ((q - 1) * (v * T)) + ρ * c ≤ c := by
    have he : c * (1 - ρ) = exp ((q - 1) * (v * T)) := div_mul_cancel₀ _ hpos.ne'
    linarith only [he]
  refine ⟨max (u.card * c) 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro I s A hd
  exact (finite_roots blocks hX hμ hη.le hq hv hρ.le h₁ hu hnet hd
    (Or.inl h₂)).trans (le_max_left _ _)

/-- No strict loss in the block moment is required when all times agree. -/
theorem same_time_of_blocks (blocks : ∀ P ∈ K, Nonempty (Block μ K X P η T q v ρ))
    (hX : MeasurableSet X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hη : 0 < η)
    (hK : IsCompact K) (hq : 1 < q) (hv : 0 ≤ v) (hρ : ρ ≤ 1) :
    ∃ C > 0, ∀ (I : Type) (s : Finset I) (A : I → Assignment X K (η/2)),
      Set.PairwiseDisjoint (↑s) (fun j => (A j).part.piece) →
      (∀ i ∈ s, ∀ j ∈ s, (A i).part.time = (A j).part.time) →
      ∑ i ∈ s, (A i).moment μ q v ≤ C := by
  obtain ⟨u, hu, hnet⟩ := roots_exist hK (sub_pos.mpr (half_lt_self hη))
  refine ⟨max (u.card * exp ((q - 1) * (v * T))) 1,
    zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro I s A hd ht
  exact (finite_roots blocks hX hμ hη.le hq hv hρ le_rfl hu hnet hd
    (Or.inr ht)).trans (le_max_left _ _)

variable {a : Family V} {R H : ℝ} {B : Type*}

theorem grid_strong (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (hx : a.Preserves X)
    (hm : MeasurableSet X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hX : ∀ x ∈ X, ‖x‖ ≤ R)
    (hH₀ : 0 ≤ H) (hH : ∀ i, a.duration i ≤ H)
    (hK : IsCompact K) (hq : 1 < q) (hv : 0 ≤ v) (hg : GridGaps a K R H q v B) :
    ∃ δ > 0, ∃ C > 0, Strong μ K X δ q v C := by
  obtain ⟨δ, hδ, U, he⟩ := common_grid_moment ha hp hx hX hH₀ hH hK hq hv hg
  rw [Filter.eventually_pure] at he
  obtain ⟨σ, hσ, hσ', hb⟩ := he
  exact ⟨δ/2, half_pos hδ, strong_of_blocks hb hm hμ hδ hK hq hv hσ hσ'⟩

theorem shannon_strong (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (hx : a.Preserves X)
    (hm : MeasurableSet X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hX : ∀ x ∈ X, ‖x‖ ≤ R)
    (hH₀ : 0 ≤ H) (hH : ∀ i, a.duration i ≤ H)
    (hK : IsCompact K) (hv : 0 ≤ v) (hg : GridGaps a K R H 1 v B) :
    ∃ δ > 0, ∀ᶠ α : ℝ in 𝓝[>] 0, ∃ C > 0, Strong μ K X δ (1 + α) v C := by
  obtain ⟨δ, hδ, U, he⟩ := common_shannon_tilt ha hp hx hX hH₀ hH hK hv hg
  rw [Filter.eventually_map] at he
  refine ⟨δ/2, half_pos hδ, ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with α hα hpos
  obtain ⟨σ, hσ, hσ', hb⟩ := hα
  exact strong_of_blocks hb hm hμ hδ hK (lt_add_of_pos_right _ hpos) hv hσ hσ'

end JointCap
