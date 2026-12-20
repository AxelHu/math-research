import TangentChains.LawSize
import TangentChains.ContactLimits

/-! The stability criterion of Section 8 forces finite coverage for
every finite-measure family with the specified value formula.
Neither closedness nor pointedness of the cone is needed here. -/

noncomputable section
namespace TangentChains

open ChainOptima ChainOptima.Positive MeasureTheory SharpChain SharpChain.Sample Filter
open scoped Classical

variable {E ι α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace α] [PartialOrder α] [MeasurableSingletonClass α] (C : Family E α)
    {g : ι → E →ₗ[ℝ] ℝ} {A : Set α} {T : ℕ → Finset α}

theorem stable_regions (hk : Submodule.span ℝ C.cone = ⊤) (hs : StableFor C.cone ι)
    (hg : C.formula g) (hl : IndicatorLimit T A) (ht : ∀ j, LinearSet (T j)) :
    ∀ᶠ j in atTop, C.region (C.cost (T j)) = C.region (C.mass Aᶜ) := by
  have hu := slack_upper C hl ht
  have h := hs _ _ (slack_maximum C hg A) (fun p hp => sub_nonneg.mpr (hu _ hp))
  have hn (j : ℕ) (p : E) (hp : p ∈ C.cone) : 0 ≤ slack C A p + variation C A (T j) p := by
    rw [slack_shift C hp hl.countable]
    exact sub_nonneg.mpr (C.cost_upper (ht j) p hp)
  have he := h.eventual hk (variation_limit C hl) (variation_in_face C hl ht) hn
  filter_upwards [he] with j hj
  ext p
  change (p ∈ C.cone ∧ C.value p = C.cost (T j) p) ↔ (p ∈ C.cone ∧ C.value p = C.mass Aᶜ p)
  refine and_congr_right fun hp => ?_
  have hh := hj p hp
  rw [slack_shift C hp hl.countable,slack,sub_eq_zero,sub_eq_zero] at hh
  exact eq_comm.trans (hh.trans eq_comm)

theorem stable_sequence_support (hk : Submodule.span ℝ C.cone = ⊤) (hs : StableFor C.cone ι)
    (hg : C.formula g) (hl : IndicatorLimit T A) (ht : ∀ j, LinearSet (T j)) :
    ∃ F : Finset α, ∀ᶠ j in atTop, ∀ p ∈ C.cone, BestChain (C.law p) (T j) →
      positiveCore (atom (C.law p)) (T j) ⊆ F := by
  obtain ⟨F,hF⟩ := C.common_support (slack_upper C hl ht) (Set.Subset.refl _)
  refine ⟨F,?_⟩
  filter_upwards [stable_regions C hk hs hg hl ht] with j hj
  intro p hp h
  refine hF (T j) (ht j) ?_ p ?_
  · intro q hq
    rw [← hj] at hq
    exact (C.best_iff hq.1).mpr ⟨ht j,hq.2.symm⟩
  rw [← hj]
  exact ⟨hp,((C.best_iff hp).mp h).2.symm⟩

theorem stable_coverage (hk : Submodule.span ℝ C.cone = ⊤) (hs : StableFor C.cone ι)
    (hg : C.formula g) : C.boundedCores C.cone := by
  rw [family_coverage C (Set.Subset.refl _)]
  by_contra! h
  choose p hp T ht hc using h
  obtain ⟨φ,A,hφ,hl⟩ := indicator_subsequence T
  obtain ⟨F,hF⟩ := stable_sequence_support C hk hs hg hl (fun j => (ht (φ j)).1)
  obtain ⟨j,hj,hj'⟩ := (hF.and (eventually_ge_atTop F.card)).exists
  have hb := Finset.card_le_card (hj _ (hp (φ j)) (ht (φ j)))
  exact (hc (φ j)).not_ge (hb.trans (hj'.trans (hφ.id_le j)))

end TangentChains
