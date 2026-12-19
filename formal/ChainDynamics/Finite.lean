import ChainDynamics.Integrability

/-! For finite input support, every iterate stays finitely supported.
An arbitrary real submodular function can be integrated against these
laws, even if it is not measurable on the whole lattice. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Filter
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

def FinitelyCarried (μ : Measure X) : Prop := ∃ s : Set X, s.Finite ∧ s ∈ ae μ

namespace FinitelyCarried

variable {μ ν : Measure X}

theorem add (h : FinitelyCarried μ) (h' : FinitelyCarried ν) : FinitelyCarried (μ + ν) := by
  obtain ⟨s, hs, hs'⟩ := h
  obtain ⟨t, ht, ht'⟩ := h'
  refine ⟨s ∪ t, hs.union ht, ?_⟩
  change (μ + ν) (s ∪ t)ᶜ = 0
  rw [Measure.add_apply, measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_left) hs',
    measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_right) ht', add_zero]

theorem smul (h : FinitelyCarried μ) (a : ℝ≥0∞) : FinitelyCarried (a • μ) := by
  obtain ⟨s, hs, hs'⟩ := h
  refine ⟨s, hs, ?_⟩
  change (a • μ) sᶜ = 0
  have hz : μ sᶜ = 0 := hs'
  rw [Measure.smul_apply, hz, smul_zero]

theorem image {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (h : FinitelyCarried μ) {f : X → Y} (hf : Measurable f) :
    FinitelyCarried (μ.map f) := by
  obtain ⟨s, hs, hs'⟩ := h
  refine ⟨f '' s, hs.image f, ?_⟩
  change μ.map f (f '' s)ᶜ = 0
  rw [Measure.map_apply hf (hs.image f).measurableSet.compl]
  exact measure_mono_null (fun x hx hx' => hx ⟨x, hx', rfl⟩) hs'

variable [MeasurableSingletonClass X]

theorem integrable [IsFiniteMeasure μ] (h : FinitelyCarried μ) (f : X → ℝ) : Integrable f μ := by
  obtain ⟨s, hs, hs'⟩ := h
  have hh : Integrable f (μ.restrict s) := IntegrableOn.of_finite hs
  have he : μ.restrict s = μ := Measure.restrict_eq_self_of_ae_mem hs'
  rwa [he] at hh

theorem prod [SFinite μ] (h : FinitelyCarried μ) : FinitelyCarried (μ.prod μ) := by
  obtain ⟨s, hs, hs'⟩ := h
  refine ⟨s ×ˢ s, hs.prod hs, ?_⟩
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (hs.measurableSet.prod hs.measurableSet)).mpr
  filter_upwards [hs'] with x hx
  filter_upwards [hs'] with y hy
  exact ⟨hx, hy⟩

variable [Lattice X] (op : Operations X) {p : ProbabilityMeasure X}

theorem step (h : FinitelyCarried (p : Measure X)) (f : X → ℝ) (hf : Submodular f) :
    FinitelyCarried (op.uncross p : Measure X) ∧
    (∫ x, f x ∂(op.uncross p : Measure X)) ≤ ∫ x, f x ∂(p : Measure X) := by
  have hm := h.prod.image op.meet
  have hj := h.prod.image op.join
  exact ⟨(hm.add hj).smul (1 / 2), (op.local_step p hf (h.integrable f)
    (hm.integrable f) (hj.integrable f)).2⟩

theorem iteration (h : FinitelyCarried (p : Measure X)) (f : X → ℝ) (hf : Submodular f)
    (n : ℕ) : FinitelyCarried (op.iterate p n : Measure X) ∧
    (∫ x, f x ∂(op.iterate p n : Measure X)) ≤ ∫ x, f x ∂(p : Measure X) := by
  induction n with
  | zero => exact ⟨h, le_rfl⟩
  | succ n ih =>
    rw [op.iterate_succ]
    obtain ⟨ht, he⟩ := ih.1.step op f hf
    exact ⟨ht, he.trans ih.2⟩

end FinitelyCarried

end AnalyticSpectrum.Uncross
