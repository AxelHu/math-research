module

public import CommutingLifts.CumulantsMobiusChains

/-!
# A distinguished block and the fibers of its separating cut
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace ChainWeight

open Chains Restrictions Finset
open scoped Classical

variable {s : ℕ}

def key (p : Part s) (i : Clr s) : Quotient p := Quotient.mk p i

theorem key_eq {p : Part s} {a b : Clr s} :
    key p a = key p b ↔ p a b := Quotient.eq

/-- Separate the block of the distinguished color from all other blocks. -/
@[instance_reducible] def cut (p : Part s) : Part s :=
  Setoid.ker fun i => key p i = key p none

theorem cut_eq {p : Part s} {a b : Clr s} :
    cut p a b ↔ (key p a = key p none ↔ key p b = key p none) := by
  rw [cut,Setoid.ker_def,eq_iff_iff]

theorem proper {p : Part s} (hp : p ≠ ⊤) : cut p ≠ ⊤ := by
  intro e
  have h (i : Clr s) : key p i = key p none :=
    (cut_eq.mp (show cut p i none by rw [e]; trivial)).mpr rfl
  apply hp
  apply top_le_iff.mp
  intro a b _
  exact key_eq.mp ((h a).trans (h b).symm)

/-- Move the distinguished block to the block k, allowing k to be itself. -/
def move (p : Part s) (k : Quotient p) (i : Clr s) :=
  if key p i = key p none then k else key p i

@[instance_reducible] def merge (p : Part s) (k : Quotient p) : Part s :=
  Setoid.ker (move p k)

theorem merge_eq {p : Part s} {k : Quotient p} {a b : Clr s} :
    merge p k a b ↔ move p k a = move p k b := Setoid.ker_def

theorem same_block (p : Part s) : merge p (key p none) = p := by
  apply Setoid.ext
  intro a b
  rw [merge_eq,← key_eq]
  unfold move
  split_ifs <;> grind

theorem meet_cut (p : Part s) (k : Quotient p) : merge p k ⊓ cut p = p := by
  apply Setoid.ext
  intro a b
  change (merge p k a b ∧ cut p a b) ↔ p a b
  rw [merge_eq,cut_eq,← key_eq]
  unfold move
  split_ifs <;> grind

theorem merged (p : Part s) (k : Quotient p) (a : Clr s)
    (ha : key p a ≠ key p none) : merge p k a none ↔ key p a = k := by
  simp [move,ha]

theorem distinguish {p : Part s} {k t : Quotient p} (h : merge p k = merge p t)
    (hk : k ≠ key p none) : k = t := by
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective k
  have h₁ := (merged p _ a hk).mpr rfl
  change merge p (key p a) = merge p t at h
  rw [h] at h₁
  exact (merged p _ a hk).mp h₁

theorem merge_injective (p : Part s) : Function.Injective (merge p) := by
  intro k t h
  by_cases hk : k = key p none
  · by_cases ht : t = key p none
    · exact hk.trans ht.symm
    · exact (distinguish h.symm ht).symm
  · exact distinguish h hk

theorem classify {p q : Part s} (h : q ⊓ cut p = p) (k : Quotient p)
    (hk : ∀ i, key p i ≠ key p none → (q i none ↔ key p i = k)) :
    q = merge p k := by
  have hpq : p ≤ q := h ▸ inf_le_left
  apply Setoid.ext
  intro a b
  rw [merge_eq]
  by_cases ha : key p a = key p none
  · have h₀ : q a none := hpq (key_eq.mp ha)
    by_cases hb : key p b = key p none
    · have h₁ : q b none := hpq (key_eq.mp hb)
      exact iff_of_true (q.trans h₀ (q.symm h₁)) (by simp [move, ha, hb])
    · rw [show q a b ↔ q b none from
        ⟨fun e => q.trans (q.symm e) h₀, fun e => q.trans h₀ (q.symm e)⟩, hk b hb]
      simp [move,ha,hb,eq_comm]
  · by_cases hb : key p b = key p none
    · have h₁ : q b none := hpq (key_eq.mp hb)
      rw [show q a b ↔ q a none from
        ⟨fun e => q.trans e h₁, fun e => q.trans e (q.symm h₁)⟩, hk a ha]
      simp [move,ha,hb]
    · rw [move,move,ite_eq_right ha,ite_eq_right hb,key_eq]
      refine ⟨fun e => ?_,fun e => hpq e⟩
      have he : (q ⊓ cut p) a b := ⟨e,cut_eq.mpr (iff_of_false ha hb)⟩
      rwa [h] at he

theorem merge_surjective {p q : Part s} (h : q ⊓ cut p = p) :
    ∃ k, merge p k = q := by
  have hpq : p ≤ q := h ▸ inf_le_left
  by_cases he : ∃ a, key p a ≠ key p none ∧ q a none
  · obtain ⟨a,ha,h₀⟩ := he
    refine ⟨key p a, (classify h _ ?_).symm⟩
    intro b hb
    rw [key_eq]
    refine ⟨fun e => ?_,fun e => q.trans (hpq e) h₀⟩
    have h₁ : (q ⊓ cut p) b a := ⟨q.trans e (q.symm h₀),cut_eq.mpr (iff_of_false hb ha)⟩
    rwa [h] at h₁
  · refine ⟨key p none, (classify h _ ?_).symm⟩
    exact fun i hi => iff_of_false (fun e => he ⟨i,hi,e⟩) hi

/-- The quotient after a genuine merge consists of the original blocks
other than the distinguished one. -/
theorem block_count {p : Part s} {k : Quotient p} (hk : k ≠ key p none) :
    blocks (merge p k) = blocks p - 1 := by
  let f : Clr s → {z : Quotient p // z ≠ key p none} := fun i =>
    ⟨move p k i, by unfold move; split <;> assumption⟩
  have hs : Function.Surjective f := by
    rintro ⟨z,hz⟩
    obtain ⟨a,rfl⟩ := Quotient.mk_surjective z
    exact ⟨a,Subtype.ext (ite_eq_right hz)⟩
  have he : merge p k = Setoid.ker f := by
    apply Setoid.ext
    intro a b
    rw [merge_eq,Setoid.ker_def]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  rw [he,blocks,Fintype.card_congr (Setoid.quotientKerEquivOfSurjective f hs)]
  rw [Fintype.card_subtype_compl (fun z => z = key p none), Fintype.card_subtype_eq]
  rfl

theorem one_block : blocks (⊤ : Part s) = 1 := by
  rw [blocks]
  apply Fintype.card_eq_one_of_forall_eq (i := key _ none)
  intro x
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  exact Quotient.sound (s := (⊤ : Part s)) (by trivial)

theorem many_blocks {p : Part s} (hp : p ≠ ⊤) : 1 < blocks p := by
  rw [← one_block (s := s)]
  exact block_drop p ⊤ (lt_top_iff_ne_top.mpr hp)

theorem merge_sum (p : Part s) (hp : p ≠ ⊤) :
    ∑ k : Quotient p, weight (merge p k) = 0 := by
  let := partType s
  rw [← weisner _ p (proper hp)]
  apply Finset.sum_bij (fun k _ => merge p k)
  · exact fun k _ => mem_filter.mpr ⟨mem_univ _, meet_cut p k⟩
  · exact fun _ _ _ _ h => merge_injective p h
  · intro q hq
    obtain ⟨k,hk⟩ := merge_surjective (mem_filter.mp hq).2
    exact ⟨k,mem_univ _,hk⟩
  · exact fun _ _ => rfl

end ChainWeight
end Cumulants

end
end CommutingLifts
