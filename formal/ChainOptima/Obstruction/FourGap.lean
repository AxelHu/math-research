import ChainOptima.Obstruction.FourLaw

/-! All laws in the nonnegative cone have positive gaps. On the
three-dimensional section b = 0, every optimum has the same
positive core as the universal two-point chain. -/

noncomputable section
namespace ChainOptima.Obstruction.Four

open SharpChain SharpChain.Sample MeasureTheory Node
open scoped Classical

variable {μ : Measure Node} [IsFiniteMeasure μ] {a b c d : ℝ}

theorem Models.all_finite (h : Models μ a b c d) : AllFinite μ := by
  intro C hc
  by_cases ht : ∃ i, test i ∈ C
  · obtain ⟨i,hi⟩ := ht
    exact (Set.finite_singleton (test i)).subset fun _ hx =>
      test_only (hc.linear.total hx hi)
  by_cases hl : ∃ i, leaf i ∈ C
  · obtain ⟨i,hi⟩ := hl
    exact (branch i).finite_toSet.subset fun _ hx => leaf_branch (hc.linear.total hx hi)
  rcases h.legal.c0.eq_or_lt with hz|hz
  · have hd := (h.legal.degenerate hz.symm).1
    apply (Set.finite_singleton root).subset
    intro x hx
    have hp : 0 < atom μ x := hc.pos hx
    rw [h x] at hp
    cases x with
    | root => exact Set.mem_singleton _
    | spine i => cases i <;> simp [w,hd] at hp
    | leaf i => exact (hl ⟨i,hx⟩).elim
    | test i => exact (ht ⟨i,hx⟩).elim
  have hb : μ.real Cᶜ < μ.real Set.univ - (a+d) := by
    rw [hc.optimal,h.value]
    linarith only [hz]
  obtain ⟨T,hT,hlt⟩ := countable_approximation μ (Set.to_countable C) hb
  have hi := prefix_bound T (fun i hx => ht ⟨i,hT hx⟩) (fun i hx => hl ⟨i,hT hx⟩)
  have hm := measureReal_mono (μ := μ) (Finset.coe_subset.mpr hi)
  rw [measureReal_compl T.measurableSet] at hlt
  linarith only [hm,hlt,h.prefix (T.sup depth)]

theorem Models.gap (h : Models μ a b c d) : ∃ e, DistanceGap μ e :=
  (gap_criterion μ).mpr h.all_finite

variable {T : Finset Node}

theorem Models.core_subset (h : Models μ a 0 c d) (ht : BestChain μ T) :
    positiveCore (atom μ) T ⊆ branch 0 := by
  intro x hx
  obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hx
  have he := (h.best_iff.mp ht).2
  by_cases hz : ∃ i, test i ∈ T
  · obtain ⟨i,hi⟩ := hz
    have hs : (T : Set Node) ⊆ {test i} := fun _ hy => test_only (ht.1 hy hi)
    have hm : μ.real T ≤ atom μ (test i) := measureReal_mono hs
    have hx' : x = test i := hs hx
    rw [hx',h (test i)] at hp
    rw [he,h (test i)] at hm
    linarith only [hp,hm,h.legal.test_small i]
  by_cases hl : leaf 0 ∈ T
  · exact leaf_branch (ht.1 hx hl)
  have hc : c = 0 := by
    by_cases hf : ∃ i, leaf i ∈ T
    · obtain ⟨i,hi⟩ := hf
      cases i with
      | zero => exact (hl hi).elim
      | succ i =>
        have hs : T ⊆ branch (i+1) := fun _ hy => leaf_branch (ht.1 hy hi)
        have hm := measureReal_mono (μ := μ) (Finset.coe_subset.mpr hs)
        rw [he,h.terminal,probe] at hm
        linarith only [hm,h.legal.c0,mul_nonneg h.legal.d0 (sq_nonneg (r i))]
    have hi := prefix_bound T (fun i hy => hz ⟨i,hy⟩) (fun i hy => hf ⟨i,hy⟩)
    have hm := (measureReal_mono (μ := μ) (Finset.coe_subset.mpr hi)).trans (h.prefix _)
    linarith only [hm,he,h.legal.c0]
  have hd := (h.legal.degenerate hc).1
  rw [h x] at hp
  cases x with
  | root => simp [branch,prefixSet]
  | spine i => cases i <;> simp [w,hd] at hp
  | leaf i => cases i <;> simp [w,hd,hc] at hp
  | test i => exact (hz ⟨i,hx⟩).elim

theorem Models.unique_core (h : Models μ a 0 c d) (ht : BestChain μ T) :
    positiveCore (atom μ) T = positiveCore (atom μ) (branch 0) := by
  let U := positiveCore (atom μ) T
  have hs := h.core_subset ht
  have hm : μ.real U = μ.real (branch 0) := by
    unfold U
    rw [real_atoms,positiveCore_sum (atom_nonneg μ),← real_atoms μ T,
      (h.best_iff.mp ht).2,h.universal]
  apply Finset.Subset.antisymm
  · exact fun _ hx => Finset.mem_filter.mpr ⟨hs hx,(Finset.mem_filter.mp hx).2⟩
  intro x hx
  obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hx
  change x ∈ U
  by_contra hn
  have hi : insert x U ⊆ branch 0 := Finset.insert_subset hx hs
  have hu := measureReal_mono (μ := μ) (Finset.coe_subset.mpr hi)
  rw [← hm,real_atoms,Finset.sum_insert hn,← real_atoms μ U] at hu
  exact (not_lt.mpr hu) (lt_add_of_pos_left _ hp)

end ChainOptima.Obstruction.Four
