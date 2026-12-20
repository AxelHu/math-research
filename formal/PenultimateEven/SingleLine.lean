import PenultimateEven.Reduction
import PenultimateEven.Seed

/-! The single-line support result. The geometric input concerns only
orders of evaluations on the center permutations, on a graph with
no free inputs and all edges meeting the frozen clique present. -/
open Finset LineArrangementCutoff PlaneDiagonals

namespace PenultimateEven

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {a : ι → ℕ} {P : Graph ι → Prop} {t h : ℕ}

def OrderInput (a : ι → ℕ) (P : Graph ι → Prop) (h : ℕ) : Prop :=
  (∀ i, a i = 0) → ∀ H : Finset ι, H.card = h → ∀ g, P g →
    (∀ i ∈ H, ∀ j, j ≠ i → j ∈ g i) → ∀ c, Universal (induced H g) c →
      ∃ b, OrderEquation (induced {c} (induced H g)) b

theorem single_line (R : Rules (2*h+4) a P)
    (T : Total a P (totalValue (Fintype.card ι) t))
    (he : Fintype.card ι = t+h+4) (ht : 2 ≤ t) (O : OrderInput a P h) :
    Saturated a P h := by
  by_contra hp
  obtain ⟨zero,H,hh,g,hg,allH,_⟩ := (saturation_or_star R T he ht).resolve_left hp
  have Z : Best P H g := by
    refine ⟨hg,fun i hi j _ hij => allH i hi j hij.symm,?_⟩
    intro y hy _
    apply sum_le_sum
    intro i hi
    have small : y i ⊆ univ.erase i := fun j hj =>
      mem_erase.mpr ⟨ne_of_mem_of_not_mem hj (R.loopless hy i),mem_univ _⟩
    have large : univ.erase i ⊆ g i := fun j hj => allH i hi j (mem_erase.mp hj).1
    exact card_le_card (small.trans large)
  have C : Clique a P H := ⟨fun i _ => zero i,g,hg,Z.full⟩
  have four := reduce_four R T he C hh Z hp
  have ho := card_outside H
  apply four.inconsistent (by omega)
  rintro _ ⟨y,F,rfl⟩ c U
  apply O zero H hh y F.mem _ c U
  intro i hi j hj
  rw [F.same i hi]
  exact allH i hi j hj

theorem block_size (R : Rules (2*h+4) a P)
    (T : Total a P (totalValue (Fintype.card ι) t))
    (he : Fintype.card ι = t+h+4) (ht : 2 ≤ t) (O : OrderInput a P h) :
    ∃ g i, P g ∧ a i = 0 ∧ (univ.erase i \ g i).card = t+1 := by
  obtain ⟨g,i,hg,hi,hd⟩ := single_line R T he ht O
  have sub : g i ⊆ univ.erase i := fun j hj =>
    mem_erase.mpr ⟨ne_of_mem_of_not_mem hj (R.loopless hg i),mem_univ _⟩
  refine ⟨g,i,hg,hi,?_⟩
  rw [card_sdiff_of_subset sub,card_erase_of_mem (mem_univ i),card_univ,he,hd]
  omega

end PenultimateEven
