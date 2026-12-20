import ChainOptima.Isolated
import Mathlib.Data.Finset.Card

/-! A family closed under deletion. To find its isolated maximizers
we may first require that a specified element be present. -/

noncomputable section
namespace ChainOptima

open scoped Classical

variable {α : Type*} {P : Set (Finset α)} {w : α → ℝ} {n : ℕ}

structure Admissible (P : Set (Finset α)) (w : α → ℝ) (n : ℕ) : Prop where
  empty : ∅ ∈ P
  subset : ∀ {T U : Finset α}, T ∈ P → U ⊆ T → U ∈ P
  size : ∀ T ∈ P, T.card ≤ n
  pos : ∀ T ∈ P, ∀ x ∈ T, 0 < w x

def removeOne (P : Set (Finset α)) (x : α) : Set (Finset α) :=
  {T | x ∉ T ∧ insert x T ∈ P}

theorem Admissible.remove (h : Admissible P w (n+1)) {x : α} (hx : {x} ∈ P) :
    Admissible (removeOne P x) w n := by
  refine ⟨⟨Finset.notMem_empty _,hx⟩,?_,?_,?_⟩
  · intro T U hT hU
    exact ⟨fun h' => hT.1 (hU h'),h.subset hT.2 (Finset.insert_subset_insert x hU)⟩
  · intro T hT
    have hs := h.size _ hT.2
    rw [Finset.card_insert_of_notMem hT.1] at hs
    exact Nat.le_of_succ_le_succ hs
  intro T hT y hy
  exact h.pos _ hT.2 y (Finset.mem_insert_of_mem hy)

theorem Isolated.require {x : α} (h : Isolated (removeOne P x) w) :
    Isolated {T ∈ P | x ∈ T} w := by
  obtain ⟨T,⟨hx,hT⟩,F,e,he,ht⟩ := h
  refine ⟨insert x T,⟨hT,Finset.mem_insert_self _ _⟩,insert x F,e,he,?_⟩
  rintro U ⟨hU,hu⟩ hb
  have hm : U.erase x ∈ removeOne P x := ⟨Finset.notMem_erase _ _,by rwa [Finset.insert_erase hu]⟩
  have hu' := Finset.add_sum_erase U w hu
  rw [Finset.sum_insert hx] at hb ⊢
  obtain ⟨heq,hsub⟩ := ht _ hm (by linarith only [hb,hu'])
  refine ⟨by linarith only [heq,hu'],?_⟩
  exact (Finset.insert_erase hu) ▸ Finset.insert_subset_insert x hsub

def meeting (P : Set (Finset α)) (F : Finset α) : Set (Finset α) :=
  {T | T = ∅ ∨ T ∈ P ∧ ∃ x ∈ F, x ∈ T}

theorem Admissible.meeting_subset (h : Admissible P w n) (F : Finset α) :
    meeting P F ⊆ P := by
  rintro T (rfl|hT)
  · exact h.empty
  exact hT.1

theorem Admissible.meeting_isolated (h : Admissible P w n) (F : Finset α)
    (hi : ∀ x : α, {x} ∈ P → Isolated {T ∈ P | x ∈ T} w) :
    Isolated (meeting P F) w := by
  induction F using Finset.induction_on with
  | empty =>
    have he : meeting P ∅ = {∅} := by ext T; simp [meeting]
    rw [he]
    exact Isolated.singleton _ _
  | @insert x F _ ih =>
    have he : meeting P (insert x F) = meeting P F ∪ {T ∈ P | x ∈ T} := by
      ext T
      simp only [meeting,Set.mem_setOf_eq,Set.mem_union,Finset.exists_mem_insert]
      rw [and_or_left,@or_comm (T ∈ P ∧ x ∈ T) _,or_assoc]
    rw [he]
    by_cases hx : {x} ∈ P
    · exact ih.union (hi x hx)
    have hem : {T ∈ P | x ∈ T} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro T ⟨hT,ht⟩
      exact hx (h.subset hT (Finset.singleton_subset_iff.mpr ht))
    rwa [hem,Set.union_empty]

end ChainOptima
