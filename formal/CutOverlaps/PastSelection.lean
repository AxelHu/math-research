import CutOverlaps.PastRecovery

/-! Uniform on finite disjoint tests implies a common measurable
exceptional set for all deterministic directions. No uncountable
union of null sets is used. -/
noncomputable section
open MeasureTheory Set
open scoped Classical Function
namespace CutOverlaps.Dictionary.Past

variable {Ω ι : Type*} {G : MeasurableSpace Ω} [M : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem select_exception (sub : G ≤ M) {E : ι → Set Ω}
    (known : ∀ i, MeasurableSet[G] (E i)) {η : ℝ} (pos : 0 < η)
    (paid : ∀ (u : ℕ → ι) (S : ℕ → Set Ω), (∀ i, MeasurableSet[G] (S i)) →
      Pairwise (Disjoint on S) → (∀ i, S i ⊆ E (u i)) →
      ∀ J : Finset ℕ, ∑ i ∈ J, μ.real (S i) ≤ η) :
    ∃ B : Set Ω, MeasurableSet[G] B ∧ μ.real B ≤ η ∧ ∀ i, E i ≤ᵐ[μ] B := by
  obtain ⟨B,inside,ct,all⟩ := Measure.exists_ae_subset_biUnion_countable μ
    (show ∀ s ∈ range E, MeasurableSet s by
      rintro _ ⟨i,rfl⟩
      exact sub _ (known i))
  have knownB : ∀ s ∈ B, MeasurableSet[G] s := by
    intro s hs
    obtain ⟨i,rfl⟩ := inside hs
    exact known i
  refine ⟨⋃₀ B,MeasurableSet.sUnion ct knownB,?_,fun i => all _ (mem_range_self _)⟩
  rcases B.eq_empty_or_nonempty with z|live
  · simpa [z] using pos.le
  obtain ⟨f,rfl⟩ := ct.exists_eq_range live
  have mf (n) := knownB _ (mem_range_self n)
  choose u hu using fun n => inside (mem_range_self n)
  let S := disjointed f
  have ms (n) : MeasurableSet[G] (S n) := MeasurableSet.disjointed mf n
  have dis : Pairwise (Disjoint on S) := disjoint_disjointed f
  have h := paid u S ms dis (fun n => by rw [hu n]; exact disjointed_le f n)
  rw [sUnion_range,←iUnion_disjointed,measureReal_def]
  apply (ENNReal.toReal_le_of_le_ofReal pos.le)
  rw [measure_iUnion dis (fun i => sub _ (ms i))]
  refine ENNReal.summable.tsum_le_of_sum_le fun J => ?_
  rw [←ENNReal.ofReal_toReal (show ∑ i ∈ J, μ (S i) ≠ ⊤ from
    ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _),
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (h J)

end CutOverlaps.Dictionary.Past
