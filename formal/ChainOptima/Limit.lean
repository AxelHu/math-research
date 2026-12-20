import ChainOptima.Countable
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Finite

/-! Limits of almost optimal chains retain the full optimal atomic
mass. The proof only tests membership on finitely many positive atoms
at a time. No topology on the underlying ordered set is used. -/

noncomputable section
namespace ChainOptima

open SharpChain MeasureTheory SharpChain.Sample Filter
open scoped Classical

variable {α δ : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure α} [IsFiniteMeasure μ]

theorem truncate_atoms (μ : Measure α) [IsFiniteMeasure μ] {e : ℝ} (he : 0 < e) :
    ∃ F : Finset α, ∀ T : Finset α,
      μ.real (positiveCore (atom μ) (T ∩ F) : Set α)ᶜ ≤ μ.real (T : Set α)ᶜ + e := by
  obtain ⟨F,hF⟩ := (controlled_measure Set.univ μ).tail e he
  refine ⟨F,?_⟩
  intro T
  have hh : Disjoint (T \ (T ∩ F)) F := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hf
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp hx
    exact hn (Finset.mem_inter.mpr ⟨ht,hf⟩)
  have ht := hF _ (Set.mem_univ _) hh
  simp only [abs_of_nonneg (atom_nonneg μ _)] at ht
  have hs := Finset.sum_sdiff (f := atom μ) (show T ∩ F ⊆ T from Finset.inter_subset_left)
  rw [outside_atoms,outside_atoms,positiveCore_sum (atom_nonneg μ)]
  linarith only [hs,ht]

def limitAtoms (μ : Measure α) (q : Ultrafilter δ) (U : δ → Finset α) : Set α :=
  {x | 0 < atom μ x ∧ ∀ᶠ i in q, x ∈ U i}

variable {q : Ultrafilter δ} {U : δ → Finset α}

omit [MeasurableSingletonClass α] [IsFiniteMeasure μ] in
theorem limit_inside (μ : Measure α) (q : Ultrafilter δ) (U : δ → Finset α) (F : Finset α) :
    ∀ᶠ i in q, (positiveCore (atom μ) (U i ∩ F) : Set α) ⊆ limitAtoms μ q U := by
  have aux : ∀ᶠ i in q, ∀ x ∈ F, x ∈ U i → ∀ᶠ k in q, x ∈ U k := by
    apply (eventually_all_finset F).mpr
    intro x _
    exact Ultrafilter.eventually_imp.mpr fun h => Eventually.of_forall fun _ => h
  filter_upwards [aux] with i hi x hx
  obtain ⟨ht,hp⟩ := Finset.mem_filter.mp hx
  obtain ⟨hu,hf⟩ := Finset.mem_inter.mp ht
  exact ⟨hp,hi x hf hu⟩

variable [PartialOrder α]

theorem limit_complete (μ : Measure α) [IsFiniteMeasure μ]
    (h : ∀ e : ℝ, 0 < e → ∀ᶠ i in q,
      LinearSet (U i) ∧ μ.real (U i : Set α)ᶜ < chainDistance μ + e) :
    CompleteChain μ (limitAtoms μ q U) := by
  have hl : IsChain (· ≤ ·) (limitAtoms μ q U) := by
    intro x hx y hy _
    obtain ⟨i,⟨⟨hi,_⟩,hxi⟩,hyi⟩ := (((h 1 one_pos).and hx.2).and hy.2).exists
    exact hi hxi hyi
  have hp : limitAtoms μ q U ⊆ atoms μ := fun _ hx => hx.1
  refine ⟨hp,hl,le_antisymm ?_ (distance_le_countable μ ((atoms_countable μ).mono hp) hl)⟩
  by_contra! hgt
  let e := (μ.real (limitAtoms μ q U)ᶜ - chainDistance μ)/2
  have he : 0 < e := half_pos (sub_pos.mpr hgt)
  obtain ⟨F,hF⟩ := truncate_atoms μ he
  obtain ⟨i,⟨_,hi⟩,hs⟩ := ((h e he).and (limit_inside μ q U F)).exists
  have hh := (measureReal_mono (μ := μ) (Set.compl_subset_compl.mpr hs)).trans (hF (U i))
  dsimp [e] at hh hi
  linarith only [hi,hh]

end ChainOptima
