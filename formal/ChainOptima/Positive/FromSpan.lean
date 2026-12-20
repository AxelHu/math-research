import ChainOptima.Positive.Combination

/-! Packaging the entire positive part of a real span. -/

noncomputable section
namespace ChainOptima.Positive

open SharpChain SharpChain.Sample MeasureTheory
open scoped Classical

variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] [PartialOrder α]
    (B : ι → Measure α) [∀ i, IsFiniteMeasure (B i)]

def spanGaps : Prop :=
  ∀ μ : Measure α, IsFiniteMeasure μ → InAtomSpan B μ → ∃ e, DistanceGap μ e

omit [PartialOrder α] in
theorem realization_span {p : ι → ℝ} (hp : p ∈ positiveSpan B) :
    InAtomSpan B (realization B p) :=
  ⟨p,fun x => (realization_eval B hp {x}).symm⟩

def ofSpan (hg : spanGaps B) : Family (ι → ℝ) α where
  cone := positiveSpan B
  zero := fun S => by rw [map_zero]
  add := by
    intro p q hp hq S
    rw [map_add]
    exact add_nonneg (hp S) (hq S)
  scale := by
    intro s p hs hp S
    rw [map_smul,smul_eq_mul]
    exact mul_nonneg hs (hp S)
  law := realization B
  finite := realization_finite B
  mass := integralForm B
  eval := fun hp => realization_eval B hp
  gap := fun hp => hg _ (realization_finite B _) (realization_span B hp)

theorem span_closed (hg : spanGaps B) : IsClosed (ofSpan B hg).cone :=
  positiveSpan_closed B

theorem span_covers [Countable α] [MeasurableSingletonClass α] (hg : spanGaps B)
    (μ : Measure α) [IsFiniteMeasure μ] :
    (∃ p ∈ (ofSpan B hg).cone, (ofSpan B hg).law p = μ) ↔ InAtomSpan B μ := by
  refine ⟨?_,of_atom_span B μ⟩
  rintro ⟨p,hp,rfl⟩
  exact realization_span B hp

theorem span_core_bound [Countable α] [MeasurableSingletonClass α] (hg : spanGaps B)
    (hc : (ofSpan B hg).boundedCores (ofSpan B hg).cone) :
    ∃ F : Finset α, ∀ μ : Measure α, IsFiniteMeasure μ → InAtomSpan B μ →
      ∀ T, BestChain μ T → positiveCore (atom μ) T ⊆ F := by
  obtain ⟨F,hf⟩ := hc
  refine ⟨F,?_⟩
  intro μ hm hμ
  letI := hm
  obtain ⟨p,hp,rfl⟩ := (span_covers B hg μ).mpr hμ
  exact hf p hp

end ChainOptima.Positive
