import ChainOptima.WellOrdering
import ChainOptima.Criterion

/-! A second characterization. Requiring only attainment for every
submeasure is equivalent to positive separation for all absolutely
continuous finite measures and to well ordering of all costs. -/

noncomputable section
namespace ChainOptima

open SharpChain MeasureTheory SharpChain.Sample
open scoped Classical

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [MeasurableSingletonClass α] [IsFiniteMeasure ν] in
theorem atoms_mono (h : ν ≪ μ) : atoms ν ⊆ atoms μ := by
  intro x hx
  have hn : μ {x} ≠ 0 := fun he =>
    (ENNReal.toReal_pos_iff.mp hx).1.ne' (h he)
  exact ENNReal.toReal_pos hn (measure_ne_top _ _)

theorem atoms_restrict (μ : Measure α) (C : Set α) :
    atoms (μ.restrict C) = atoms μ ∩ C := by
  ext x
  change 0 < (μ.restrict C).real {x} ↔ 0 < μ.real {x} ∧ x ∈ C
  rw [measureReal_def,Measure.restrict_apply (measurableSet_singleton _)]
  by_cases hx : x ∈ C
  · rw [Set.singleton_inter_of_mem hx,and_iff_left hx]
    rfl
  simp [hx]

variable [PartialOrder α]

theorem finite_of_ordered_atoms (h : IsChain (· ≤ ·) (atoms μ)) (hb : ∃ T, BestChain μ T) :
    (atoms μ).Finite := by
  obtain ⟨C,hc,hf⟩ := (finite_attainment μ).mp hb
  have ht := hc.best hf
  refine hf.toFinset.finite_toSet.subset ?_
  intro x hx
  have hi : (↑(insert x hf.toFinset) : Set α) ⊆ atoms μ := by
    rw [Finset.coe_insert,hf.coe_toFinset]
    exact Set.insert_subset hx hc.pos
  have hu : LinearSet (insert x hf.toFinset) := fun _ _ hy hz => h.total (hi hy) (hi hz)
  exact (ht.extension hu (Finset.subset_insert _ _)).2
    (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,hx⟩)

theorem submeasure_criterion (μ : Measure α) [IsFiniteMeasure μ] :
    (∀ ν : Measure α, ν ≤ μ → ∃ T, BestChain ν T) ↔ ChainFiniteOn (atoms μ) := by
  constructor
  · intro h C hs hc
    have he : atoms (μ.restrict C) = C := (atoms_restrict μ C).trans (Set.inter_eq_self_of_subset_right hs)
    rw [← he] at hc ⊢
    exact finite_of_ordered_atoms hc (h _ Measure.restrict_le_self)
  intro h ν hν
  haveI : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hν
  obtain ⟨_,he⟩ := chain_finite_distance_gap ν
    (h.mono (atoms_mono (Measure.absolutelyContinuous_of_le hν)))
  exact he.attained

theorem continuous_criterion (μ : Measure α) [IsFiniteMeasure μ] :
    (∀ ν : Measure α, IsFiniteMeasure ν → ν ≪ μ → ∃ e, DistanceGap ν e) ↔
      ChainFiniteOn (atoms μ) := by
  constructor
  · intro h
    apply (submeasure_criterion μ).mp
    intro ν hν
    obtain ⟨_,he⟩ := h ν (isFiniteMeasure_of_le μ hν) (Measure.absolutelyContinuous_of_le hν)
    exact he.attained
  exact fun h ν _ hν => chain_finite_distance_gap ν (h.mono (atoms_mono hν))

end ChainOptima
