import LineArrangementCutoff.Exchange
import Mathlib.Tactic.Ring

/-! Multiple exchanges at each missing target. We specify their number by
asking for an exchange outside any smaller set of protected neighbors. -/
open Finset LineArrangementCutoff

namespace PlaneDiagonals

variable {ι : Type*} [DecidableEq ι]

structure Rules (D : ℕ) (a : ι → ℕ) (P : Graph ι → Prop) : Prop where
  nonempty : ∃ g, P g
  loopless : ∀ {g}, P g → ∀ i, i ∉ g i
  symm : ∀ {g}, P g → ∀ i j, i ∈ g j → j ∈ g i
  lower : ∀ {g}, P g → ∀ i, D ≤ 2 * (g i).card
  positive : ∀ {g}, P g → ∀ i, 0 < a i → D + 2 * a i ≤ (g i).card
  move : ∀ {g i j}, P g → a i = 0 → i ≠ j → j ∉ g i →
    ∀ H : Finset ι, (g i).card + (g i ∩ H).card < D →
    ∃ y v, P y ∧ v ∉ H ∧ Exchange g y i j v

def degree (a : ι → ℕ) (g : Graph ι) (i : ι) : ℤ :=
  (g i).card - 2 * (a i : ℤ)

def Full (H : Finset ι) (g : Graph ι) : Prop :=
  ∀ i ∈ H, ∀ j ∈ H, i ≠ j → j ∈ g i

def score (H : Finset ι) (g : Graph ι) : ℕ := ∑ i ∈ H, (g i).card

structure Best (P : Graph ι → Prop) (H : Finset ι) (g : Graph ι) : Prop where
  mem : P g
  full : Full H g
  optimal : ∀ y, P y → Full H y → score H y ≤ score H g

def Clique (a : ι → ℕ) (P : Graph ι → Prop) (H : Finset ι) : Prop :=
  (∀ i ∈ H, a i = 0) ∧ ∃ g, P g ∧ Full H g

variable {D : ℕ} {a : ι → ℕ} {P : Graph ι → Prop} {g : Graph ι} {H : Finset ι}

theorem Clique.extend (C : Clique a P H) (hg : P g) (h : Full H g)
    (s : ∀ i j, i ∈ g j → j ∈ g i) {v : ι} (ha : a v = 0) (hv : H ⊆ g v) :
    Clique a P (insert v H) := by
  refine ⟨?_, g, hg, ?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact ha
    exact C.1 i hi
  · intro i hi j hj hij
    rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
    · exact (hij rfl).elim
    · exact hv hj'
    · exact s _ _ (hv hi')
    exact h i hi' j hj' hij

theorem Clique.choose [Fintype ι] (C : Clique a P H) : ∃ g, Best P H g := by
  obtain ⟨g, ⟨hg, he⟩, ho⟩ :=
    maximize (fun y => P y ∧ Full H y) (score H) C.2
  exact ⟨g, hg, he, fun y hy hf => ho y ⟨hy, hf⟩⟩

theorem Best.forced (Z : Best P H g) (R : Rules D a P) {i : ι} (hi : i ∉ H)
    (hd : degree a g i + (g i ∩ H).card < (D : ℤ)) :
    a i = 0 ∧ H ⊆ g i := by
  unfold degree at hd
  have ha : a i = 0 := by
    have hp := R.positive Z.mem i
    omega
  refine ⟨ha, ?_⟩
  intro j hj
  by_contra hn
  obtain ⟨y, v, hy, hv, ex⟩ :=
    R.move Z.mem ha (ne_of_mem_of_not_mem hj hi).symm hn H (by omega)
  have away : ∀ l ∈ H, l ≠ j → y l = g l :=
    fun l hl h => ex.away l (ne_of_mem_of_not_mem hl hi) h (ne_of_mem_of_not_mem hl hv)
  have inc : ∀ l ∈ H, g l ⊆ y l := by
    intro l hl
    by_cases h : l = j
    · rw [h, ex.at_target]
      exact subset_insert _ _
    rw [away l hl h]
  have full : Full H y := fun l hl t ht h => inc l hl (Z.full l hl t ht h)
  have strict : score H g < score H y := by
    apply sum_lt_sum (fun l hl => card_le_card (inc l hl))
    refine ⟨j, hj, ?_⟩
    have hu : i ∉ g j := fun h => hn (R.symm Z.mem _ _ h)
    rw [ex.at_target, card_insert_of_notMem hu]
    omega
  exact (not_lt_of_ge (Z.optimal y hy full)) strict

end PlaneDiagonals
