import ChainOptima.Transfer

/-! Countable chains of positive point masses are the natural
completion of the finite-chain optimization problem. -/

noncomputable section
namespace ChainOptima

open SharpChain MeasureTheory SharpChain.Sample
open scoped Classical

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure α} [IsFiniteMeasure μ] {C : Set α}

theorem atoms_countable (μ : Measure α) [IsFiniteMeasure μ] : (atoms μ).Countable := by
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ)
    (As := fun x : α => {x}) (fun x => measurableSet_singleton x)
    (fun _ _ h => Set.disjoint_singleton.mpr h)
  exact hc.mono fun _ hx => (ENNReal.toReal_pos_iff.mp hx).1

theorem countable_approximation (μ : Measure α) [IsFiniteMeasure μ] (hc : C.Countable)
    {b : ℝ} (hb : μ.real Cᶜ < b) :
    ∃ T : Finset α, (T : Set α) ⊆ C ∧ μ.real (T : Set α)ᶜ < b := by
  haveI := hc.to_subtype
  let V (T : Finset C) := T.image (fun x : C => (x : α))
  let S (T : Finset C) := (V T : Set α)ᶜ
  have hd : Directed (· ⊇ ·) S := by
    intro T U
    exact ⟨T ∪ U,Set.compl_subset_compl.mpr
      (Finset.coe_subset.mpr (Finset.image_subset_image Finset.subset_union_left)),
      Set.compl_subset_compl.mpr
        (Finset.coe_subset.mpr (Finset.image_subset_image Finset.subset_union_right))⟩
  have he : (⋂ T, S T) = Cᶜ := by
    ext x
    refine ⟨fun hx hx' => ?_,?_⟩
    · exact Set.mem_iInter.mp hx {⟨x,hx'⟩}
        (Finset.mem_image.mpr ⟨⟨x,hx'⟩,Finset.mem_singleton_self _,rfl⟩)
    intro hx
    refine Set.mem_iInter.mpr fun T ht => ?_
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ht
    exact hx y.property
  have hi := hd.measure_iInter (μ := μ)
    (fun T => (V T).measurableSet.compl.nullMeasurableSet) ⟨∅,measure_ne_top _ _⟩
  have hl : (⨅ T, μ (S T)) < ENNReal.ofReal b := by
    rw [← hi,he]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr hb
  obtain ⟨T,hT⟩ := iInf_lt_iff.mp hl
  refine ⟨V T,?_,ENNReal.toReal_lt_of_lt_ofReal hT⟩
  intro x hx
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
  exact y.property

variable [PartialOrder α]

theorem distance_le_countable (μ : Measure α) [IsFiniteMeasure μ] (hc : C.Countable)
    (hl : IsChain (· ≤ ·) C) : chainDistance μ ≤ μ.real Cᶜ := by
  apply le_of_not_gt
  intro h
  obtain ⟨T,ht,he⟩ := countable_approximation μ hc h
  exact he.not_ge (distance_le μ T (fun _ _ hx hy => hl.total (ht hx) (ht hy)))

structure CompleteChain (μ : Measure α) (C : Set α) : Prop where
  pos : C ⊆ atoms μ
  linear : IsChain (· ≤ ·) C
  optimal : μ.real Cᶜ = chainDistance μ

def AllFinite (μ : Measure α) : Prop :=
  ∀ C : Set α, CompleteChain μ C → C.Finite

end ChainOptima
