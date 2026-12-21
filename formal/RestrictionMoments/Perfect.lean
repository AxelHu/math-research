import FourierEnvelopes.Interactions
import RestrictionMoments.PairCost

/-!
# Counting all perfect pairings by deleting the mate of a fixed vertex
-/

namespace RestrictionMoments

noncomputable section
open Finset FourierEnvelopes
open scoped Classical

variable {J : Type*} [Fintype J] [DecidableEq J]

def perfect (s : Finset J) :=
  (univ : Finset (Finset (Finset J))).filter fun E => Pairing E ∧ touched E = s

def countPairs (n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 1 (fun i t : ℕ => (2*i+1) * t) n

theorem countPairs_zero : countPairs 0 = 1 := rfl

theorem countPairs_succ (n : ℕ) :
    countPairs (n+1) = (2*n+1) * countPairs n := rfl

omit [Fintype J] in
theorem touched_card {E : Finset (Finset J)} (hE : Pairing E) :
    (touched E).card = 2 * E.card := by
  have hd : (E : Set (Finset J)).PairwiseDisjoint id :=
    fun _ he _ hf h => hE.2 _ he _ hf h
  rw [touched, card_biUnion hd]
  apply (sum_congr (g := fun _ => 2) rfl (fun e he => hE.1 e he)).trans
  rw [sum_const, smul_eq_mul, mul_comm]

omit [Fintype J] in
theorem remove_pair {E : Finset (Finset J)} (h : Pairing E)
    {i j : J} (he : ({i,j} : Finset J) ∈ E) :
    Pairing (E.erase {i,j}) ∧
    touched (E.erase {i,j}) = ((touched E).erase i).erase j := by
  refine ⟨⟨fun e ha => h.1 e (mem_of_mem_erase ha),
    fun e ha f hb => h.2 e (mem_of_mem_erase ha) f (mem_of_mem_erase hb)⟩, ?_⟩
  ext t
  constructor
  · intro ht
    obtain ⟨e,hee,hte⟩ := mem_touched.mp ht
    obtain ⟨hne,ha⟩ := mem_erase.mp hee
    have hnot := disjoint_left.mp (h.2 e ha _ he hne) hte
    refine mem_erase.mpr ⟨fun hj => hnot (by simp [hj]), mem_erase.mpr
      ⟨fun hi => hnot (by simp [hi]),mem_touched.mpr ⟨e,ha,hte⟩⟩⟩
  · intro ht
    obtain ⟨hj, ht⟩ := mem_erase.mp ht
    obtain ⟨hi, ht⟩ := mem_erase.mp ht
    obtain ⟨e,ha,hte⟩ := mem_touched.mp ht
    refine mem_touched.mpr ⟨e,mem_erase.mpr ⟨?_, ha⟩,hte⟩
    rintro rfl
    simp [hi,hj] at hte

theorem mate_cover (s : Finset J) {i : J} (hi : i ∈ s) :
    perfect s ⊆ (s.erase i).biUnion fun j =>
      (perfect ((s.erase i).erase j)).image (fun E => insert {i,j} E) := by
  intro E hE
  obtain ⟨_, h, ht⟩ := mem_filter.mp hE
  obtain ⟨e,he,hie⟩ := mem_touched.mp (ht.symm ▸ hi : i ∈ touched E)
  have h₂ := h.1 e he
  have h₁ : (e.erase i).card = 1 := by rw [card_erase_of_mem hie,h₂]
  obtain ⟨j,hj⟩ := card_eq_one.mp h₁
  have hje : j ∈ e.erase i := by rw [hj]; exact mem_singleton_self _
  have hij := (mem_erase.mp hje).1
  have hjs : j ∈ s := ht ▸ mem_touched.mpr ⟨e,he,(mem_erase.mp hje).2⟩
  have heq : e = {i,j} := by rw [← insert_erase hie,hj]
  subst e
  obtain ⟨hp,ht'⟩ := remove_pair h he
  rw [ht] at ht'
  refine mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hij,hjs⟩, mem_image.mpr
    ⟨E.erase {i,j}, mem_filter.mpr ⟨mem_univ _, hp, ht'⟩, insert_erase he⟩⟩

theorem perfect_count (s : Finset J) (n : ℕ) (h : s.card = 2*n) :
    (perfect s).card ≤ countPairs n := by
  induction n generalizing s with
  | zero =>
    rw [countPairs_zero]
    have he (E : Finset (Finset J)) (hE : E ∈ perfect s) : E = ∅ := by
      obtain ⟨_,hp,ht⟩ := mem_filter.mp hE
      have hc := touched_card hp
      rw [ht,h] at hc
      exact card_eq_zero.mp (by omega)
    exact card_le_one.mpr fun E hE F hF => (he E hE).trans (he F hF).symm
  | succ n ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < s.card)
    apply (card_le_card (mate_cover s hi)).trans
    apply card_biUnion_le.trans
    apply (sum_le_sum (g := fun _ => countPairs n) ?_).trans
    · rw [sum_const, smul_eq_mul, card_erase_of_mem hi, h, countPairs_succ,
        show 2*n.succ-1 = 2*n+1 by omega]
    · intro j hj
      exact card_image_le.trans (ih _ (by rw [card_erase_of_mem hj, card_erase_of_mem hi]; omega))

theorem countPairs_formula (n : ℕ) :
    countPairs n * (2^n * n.factorial) = (2*n).factorial := by
  induction n with
  | zero => simp [countPairs_zero]
  | succ n ih =>
    rw [countPairs_succ, Nat.factorial_succ n, pow_succ,
      show 2*n.succ = (2*n+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ (2*n),
      ← ih]
    ring

theorem countPairs_cost (n : ℕ) : (countPairs n : ℝ) * (1/2 : ℝ)^n = pairCost n := by
  unfold pairCost
  rw [← countPairs_formula]
  push_cast
  rw [show (4:ℝ)^n = 2^n * 2^n by rw [← mul_pow]; norm_num]
  rw [div_pow, one_pow]
  field_simp

end
end RestrictionMoments
