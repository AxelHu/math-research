import ChainOptima.LexChain

/-! Exact first variation. The interval of linearity depends only on
the first measure and the total mass of the second. -/

noncomputable section
namespace ChainOptima

open SharpChain

open MeasureTheory
open scoped NNReal

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [PartialOrder α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {n : ℕ} {e : ℝ}

theorem distance_gap (μ : Measure α) [IsFiniteMeasure μ]
    (hn : ∀ T : Finset α, LinearSet T → T.card ≤ n) :
    ∃ e, DistanceGap μ e := by
  obtain ⟨T,hT,ht,_,e,he,h⟩ := measure_chain_gap μ hn
  exact ⟨e,he,⟨T,hT.1,ht.symm⟩,fun U hu hh => ⟨hu,(h U hu hh).1⟩⟩

theorem DistanceGap.lex_exists (h : DistanceGap μ e) (ν : Measure α) [IsFiniteMeasure ν]
    (hn : ∀ T : Finset α, LinearSet T → T.card ≤ n) :
    ∃ T, LexChain μ ν T := by
  obtain ⟨k,hk⟩ := exists_nat_gt (ν.real Set.univ / e)
  let a := (k:ℝ≥0)
  have hs : ((1 : ℝ≥0):ℝ) * ν.real Set.univ < (a:ℝ)*e := by
    simpa [a] using (div_lt_iff₀ h.pos).mp hk
  obtain ⟨_,hh⟩ := distance_gap (a • μ + (1:ℝ≥0) • ν) hn
  obtain ⟨T,ht⟩ := hh.attained
  exact ⟨T,h.select (by simp) hs ht⟩

/-- At the closed endpoint the same chain still works. For a strictly
smaller positive perturbation all optimal chains are characterized. -/
theorem chain_first_variation (μ : Measure α) [IsFiniteMeasure μ]
    (hn : ∀ T : Finset α, LinearSet T → T.card ≤ n) :
    ∃ e : ℝ, 0 < e ∧ ∀ ν : Measure α, IsFiniteMeasure ν →
    ∃ T, LexChain μ ν T ∧ ∀ a b : ℝ≥0,
       ((b:ℝ) * ν.real Set.univ ≤ (a:ℝ)*e →
          chainDistance (a • μ + b • ν) =
            a * chainDistance μ + b * ν.real (T : Set α)ᶜ) ∧
       (0 < (b:ℝ) → (b:ℝ) * ν.real Set.univ < (a:ℝ)*e →
         ∀ U, BestChain (a • μ + b • ν) U ↔ LexChain μ ν U) := by
  obtain ⟨e,he⟩ := distance_gap μ hn
  refine ⟨e,he.pos,?_⟩
  intro η hη
  obtain ⟨T,ht⟩ := he.lex_exists η hn
  refine ⟨T,ht,?_⟩
  intro a b
  constructor
  · intro hs
    rw [← (he.keep hs ht).2,pair_real,ht.1.2]
  exact fun hb hs _ => ⟨he.select hb hs,he.keep hs.le⟩

end ChainOptima
