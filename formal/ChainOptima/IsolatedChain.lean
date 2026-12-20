import ChainOptima.FamilyGap
import SharpChain.Windows

/-! The optimal chains have finitely many distinct positive cores.
All other chains lose at least a fixed strictly positive amount. -/

noncomputable section
namespace ChainOptima

open SharpChain

open scoped Classical

variable {α : Type*} {w : α → ℝ}

def positiveCore (w : α → ℝ) (T : Finset α) := T.filter fun x => 0 < w x

theorem positiveCore_sum (hw : ∀ x, 0 ≤ w x) (T : Finset α) :
    (∑ x ∈ positiveCore w T, w x) = ∑ x ∈ T, w x := by
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  exact fun x hx hn => le_antisymm
    (le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨hx,h⟩)) (hw x)

variable [PartialOrder α]

def positiveChains (w : α → ℝ) : Set (Finset α) :=
  {T | LinearSet T ∧ ∀ x ∈ T, 0 < w x}

theorem positiveCore_mem {T : Finset α} (ht : LinearSet T) :
    positiveCore w T ∈ positiveChains w :=
  ⟨fun _ _ hx hy => ht (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1,
    fun _ hx => (Finset.mem_filter.mp hx).2⟩

theorem chain_isolation {n : ℕ} (hn : ∀ T : Finset α, LinearSet T → T.card ≤ n)
    (hw : ∀ x, 0 ≤ w x) (hf : FiniteUpper w) :
    ∃ T ∈ positiveChains w, ∃ (F : Finset α) (ε : ℝ), 0 < ε ∧
      ∀ U : Finset α, LinearSet U →
        (∑ x ∈ U, w x) ≤ (∑ x ∈ T, w x) ∧
        ((∑ x ∈ T, w x) < (∑ x ∈ U, w x) + ε →
          (∑ x ∈ U, w x) = (∑ x ∈ T, w x) ∧ positiveCore w U ⊆ F) := by
  have h : Admissible (positiveChains w) w n := by
    refine ⟨⟨fun _ _ hx _ => (Finset.notMem_empty _ hx).elim,
      fun _ hx => (Finset.notMem_empty _ hx).elim⟩,?_,fun T hT => hn T hT.1,fun _ ht => ht.2⟩
    intro T U hT hU
    exact ⟨fun _ _ hx hy => hT.1 (hU hx) (hU hy),fun x hx => hT.2 x (hU hx)⟩
  obtain ⟨T,hT,F,e,he,ht⟩ := h.isolated hf
  refine ⟨T,hT,F,e,he,?_⟩
  intro U hU
  have hh := ht _ (positiveCore_mem (w := w) hU)
  rw [positiveCore_sum hw] at hh
  exact ⟨isolated_le he (fun h' => (hh h').1),hh⟩

end ChainOptima
