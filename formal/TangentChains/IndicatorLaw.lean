import TangentChains.Indicator
import ChainOptima.Countable

/-! A countable limiting chain and the two one-sided errors between
a sequence of chains and this limit. The underlying order carries no
topology, and the measures may have diffuse parts. -/

noncomputable section
namespace TangentChains

open ChainOptima MeasureTheory SharpChain Filter Topology
open scoped Classical

variable {α : Type*} {T : ℕ → Finset α} {A : Set α}

theorem IndicatorLimit.countable (h : IndicatorLimit T A) : A.Countable := by
  have hs : (⋃ j, (T j : Set α)).Countable :=
    Set.countable_iUnion fun j => (T j).finite_toSet.countable
  refine hs.mono ?_
  intro x hx
  obtain ⟨j,hj⟩ := (h x).exists
  exact Set.mem_iUnion.mpr ⟨j,hj.mpr hx⟩

theorem IndicatorLimit.linear [PartialOrder α] (h : IndicatorLimit T A)
    (ht : ∀ j, LinearSet (T j)) : IsChain (· ≤ ·) A := by
  intro x hx y hy _
  obtain ⟨j,hx',hy'⟩ := ((h x).and (h y)).exists
  exact ht j (hx'.mpr hx) (hy'.mpr hy)

variable [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]

theorem outside_difference {B : Set α} (ha : A.Countable) (hb : B.Countable) :
    μ.real Bᶜ = μ.real Aᶜ + (μ.real (A \ B) - μ.real (B \ A)) := by
  have h₁ : Aᶜ ∪ (A \ B) = Bᶜ ∪ (B \ A) := by
    ext x
    simp only [Set.mem_union,Set.mem_compl_iff,Set.mem_diff]
    tauto
  have h₂ : Disjoint Aᶜ (A \ B) := Set.disjoint_left.mpr fun _ hx hy => hx hy.1
  have h₃ : Disjoint Bᶜ (B \ A) := Set.disjoint_left.mpr fun _ hx hy => hx hy.1
  have he := congrArg μ.real h₁
  rw [measureReal_union h₂ (ha.mono Set.diff_subset).measurableSet,
    measureReal_union h₃ (hb.mono Set.diff_subset).measurableSet] at he
  linarith only [he]

theorem IndicatorLimit.error (h : IndicatorLimit T A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, μ.real (A \ T j) < ε ∧ μ.real ((T j : Set α) \ A) < ε := by
  let S := A ∪ ⋃ j, (T j : Set α)
  have hs : S.Countable :=
    h.countable.union (Set.countable_iUnion fun j => (T j).finite_toSet.countable)
  obtain ⟨U,hu,hε⟩ := countable_approximation μ hs (lt_add_of_pos_right _ he)
  have hs' : μ.real (S \ U) < ε := by
    have hd := outside_difference μ hs U.finite_toSet.countable
    rw [Set.diff_eq_empty.mpr hu,measureReal_empty] at hd
    linarith only [hε,hd]
  filter_upwards [h.on_finset U] with j hj
  constructor
  · refine lt_of_le_of_lt (measureReal_mono ?_) hs'
    exact fun x hx => ⟨Or.inl hx.1,fun hx' => hx.2 ((hj x hx').mpr hx.1)⟩
  refine lt_of_le_of_lt (measureReal_mono ?_) hs'
  exact fun x hx => ⟨Or.inr (Set.mem_iUnion.mpr ⟨j,hx.1⟩),fun hx' => hx.2 ((hj x hx').mp hx.1)⟩

theorem IndicatorLimit.error_tendsto (h : IndicatorLimit T A) :
    Tendsto (fun j => μ.real (A \ T j) - μ.real ((T j : Set α) \ A)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [h.error μ he] with j hj
  rw [Real.dist_eq,sub_zero,abs_lt]
  exact ⟨by linarith only [hj.2,show 0 ≤ μ.real (A \ T j) from measureReal_nonneg],
    by linarith only [hj.1,show 0 ≤ μ.real ((T j : Set α) \ A) from measureReal_nonneg]⟩

end TangentChains
