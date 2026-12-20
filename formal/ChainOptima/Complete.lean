import ChainOptima.Limit

/-! Every finite measure admits an optimal countable chain of positive
point masses. If every such optimum is finite, one finite set contains
the positive cores of all sufficiently near optimal chains. -/

noncomputable section
namespace ChainOptima

open SharpChain MeasureTheory SharpChain.Sample Filter
open scoped Classical

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [PartialOrder α]
    {μ : Measure α} [IsFiniteMeasure μ] {T U : Finset α}

theorem BestChain.extension (ht : BestChain μ T) (hu : LinearSet U) (hs : T ⊆ U) :
    BestChain μ U ∧ positiveCore (atom μ) U ⊆ T := by
  have hd := (measureReal_mono (μ := μ)
    (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr hs))).trans_eq ht.2
  refine ⟨⟨hu,le_antisymm hd (distance_le μ U hu)⟩,?_⟩
  intro x hx
  obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hx
  by_contra hn
  have hi : insert x T ⊆ U := Finset.insert_subset_iff.mpr ⟨hx,hs⟩
  have he := ht.compare (insert x T) (fun _ _ hy hz => hu (hi hy) (hi hz))
  rw [outside_atoms,outside_atoms,Finset.sum_insert hn] at he
  linarith only [he,hp]

def upperFilter (α : Type*) : Ultrafilter (Finset α × ℕ) := Ultrafilter.of atTop

omit [MeasurableSpace α] [MeasurableSingletonClass α] [PartialOrder α] in
theorem upper_event (j : Finset α × ℕ) : ∀ᶠ i in upperFilter α, j ≤ i :=
  (eventually_ge_atTop j).filter_mono (Ultrafilter.of_le _)

theorem upper_limit (μ : Measure α) [IsFiniteMeasure μ] (V : Finset α × ℕ → Finset α)
    (h : ∀ j, LinearSet (V j) ∧
      μ.real (V j : Set α)ᶜ < chainDistance μ + 1 / ((j.2 : ℝ)+1)) :
    CompleteChain μ (limitAtoms μ (upperFilter α) V) := by
  apply limit_complete μ
  intro e he
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
  filter_upwards [upper_event (∅,n)] with j hj
  have hl : (n:ℝ) ≤ (j.2:ℝ) := Nat.cast_le.mpr hj.2
  have hm := one_div_le_one_div_of_le (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos)
    (add_le_add_left hl 1)
  exact ⟨(h j).1,(h j).2.trans (add_lt_add_right (hm.trans_lt hn) _)⟩

theorem complete_exists (μ : Measure α) [IsFiniteMeasure μ] :
    ∃ C, CompleteChain μ C := by
  have chooseNear (j : Finset α × ℕ) :
      ∃ T : Finset α, LinearSet T ∧
        μ.real (T : Set α)ᶜ < chainDistance μ + 1 / ((j.2:ℝ)+1) := by
    have he := one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg j.2) (one_pos : (0:ℝ)<1))
    obtain ⟨_,⟨T,ht,rfl⟩,hh⟩ := exists_lt_of_csInf_lt (outside_nonempty μ)
      (lt_add_of_pos_right (chainDistance μ) he)
    exact ⟨T,ht,hh⟩
  choose V h using chooseNear
  exact ⟨_,upper_limit μ V h⟩

theorem AllFinite.near (h : AllFinite μ) :
    ∃ (F : Finset α) (e : ℝ), 0 < e ∧ ∀ T : Finset α, LinearSet T →
      μ.real (T : Set α)ᶜ < chainDistance μ + e →
      BestChain μ T ∧ positiveCore (atom μ) T ⊆ F := by
  by_contra hn
  have bad (j : Finset α × ℕ) :
      ∃ T : Finset α, LinearSet T ∧
        μ.real (T : Set α)ᶜ < chainDistance μ + 1 / ((j.2:ℝ)+1) ∧
        ¬(BestChain μ T ∧ positiveCore (atom μ) T ⊆ j.1) := by
    by_contra hd
    have he := one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg j.2) (one_pos : (0:ℝ)<1))
    exact hn ⟨j.1,_,he,fun T ht he' => by_contra fun hh => hd ⟨T,ht,he',hh⟩⟩
  choose V hV using bad
  let C := limitAtoms μ (upperFilter α) V
  have hc : CompleteChain μ C := upper_limit μ V fun j => ⟨(hV j).1,(hV j).2.1⟩
  let H := h C hc
  have ht : BestChain μ H.toFinset := by
    refine ⟨fun _ _ hx hy => hc.linear.total (H.mem_toFinset.mp hx) (H.mem_toFinset.mp hy),?_⟩
    rw [H.coe_toFinset]
    exact hc.optimal
  have he : ∀ᶠ i in upperFilter α, H.toFinset ⊆ V i :=
    (eventually_all_finset H.toFinset).mpr fun _ hx => (H.mem_toFinset.mp hx).2
  obtain ⟨j,hj,hj'⟩ := (he.and (upper_event (H.toFinset,0))).exists
  obtain ⟨hb,hs⟩ := ht.extension (hV j).1 hj
  exact (hV j).2.2 ⟨hb,hs.trans hj'.1⟩

end ChainOptima
