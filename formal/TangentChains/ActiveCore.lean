import TangentChains.IndicatorLaw
import ChainOptima.Criterion

/-! If the limiting chain is optimal, a positive gap forces both
one-sided differences to be null for all sufficiently large indices. -/

noncomputable section
namespace TangentChains

open ChainOptima MeasureTheory SharpChain Filter
open scoped Classical

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure α} [IsFiniteMeasure μ] {A B : Set α} {T : ℕ → Finset α}

theorem null_difference (ha : A.Countable) (hb : B.Countable)
    (hs : B ⊆ A) (he : μ.real Aᶜ = μ.real Bᶜ) : μ.real (A \ B) = 0 := by
  have h := outside_difference μ ha hb
  rw [Set.diff_eq_empty.mpr hs,measureReal_empty] at h
  linarith only [h,he]

variable [PartialOrder α]

theorem IndicatorLimit.eventual_null (hl : IndicatorLimit T A) (ht : ∀ j, LinearSet (T j))
    (hg : ∃ e, DistanceGap μ e) (ha : μ.real Aᶜ = chainDistance μ) :
    ∀ᶠ j in atTop, μ.real (A \ T j) = 0 ∧ μ.real ((T j : Set α) \ A) = 0 := by
  obtain ⟨e,he⟩ := hg
  obtain ⟨B,hb,hB⟩ := countable_approximation μ hl.countable
    (ha.trans_lt (lt_add_of_pos_right _ he.pos))
  have hu := he.gap B (fun _ _ hx hy => (hl.linear ht).total (hb hx) (hb hy)) hB
  have hx := null_difference hl.countable B.finite_toSet.countable hb (ha.trans hu.2.symm)
  filter_upwards [hl.contains hb] with j hj
  have hj' := (hu.extension (ht j) hj).1
  have hy := null_difference (T j).finite_toSet.countable B.finite_toSet.countable
    (Finset.coe_subset.mpr hj) (hj'.2.trans hu.2.symm)
  exact ⟨le_antisymm ((measureReal_mono (Set.diff_subset_diff_right
    (Finset.coe_subset.mpr hj))).trans_eq hx) measureReal_nonneg,
    le_antisymm ((measureReal_mono (Set.diff_subset_diff_right hb)).trans_eq hy)
      measureReal_nonneg⟩

end TangentChains
