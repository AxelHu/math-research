module
public import CommutingLifts.ChromaticSliceCycles

/-!
# Every binary triangle cycle defines a test of the original integral matrix
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticSlice

open Finset
open scoped Classical

variable {V P : Type*} [Fintype V] [LinearOrder V] [AddCommGroup P]
variable {G : Graph V} {w : V → V → V → P} {i j k : V}

/-- Evaluate a triangle chain against a labelled state. Only exterior
vertices can matter because of the diagonal identities. -/
def cycleTest (G : Graph V) (w : V → V → V → P) : Test G 2 1 P :=
  Finsupp.linearCombination ℤ fun e ↦ ∑ k, e.b k • w e.i e.j k

theorem Cycle.read_ordered (h : Cycle G w) (a : Source V 2 1)
    (ha : i < j ∧ 2 < a.val i + a.val j) :
    readPair (cycleTest G w) i j a.val = ∑ k, a.val k • w i j k := by
  by_cases he : G i j
  · rw [readPair, edgeVector_active a ha he, cycleTest,
      Finsupp.linearCombination_single, one_smul]
    change (∑ k, cut i j a.val k • w i j k) = _
    refine sum_congr rfl fun k _ ↦ ?_
    by_cases hki : k=i
    · subst k; simp [h.end_left]
    by_cases hkj : k=j
    · subst k; simp [h.end_right]
    simp [cut,hki,hkj]
  · have hh : ¬ G (min i j) (max i j) := by rwa [min_eq_left ha.1.le,max_eq_right ha.1.le]
    rw [read_absent _ hh]
    exact (sum_eq_zero fun k _ ↦ by rw [h.absent i j k hh, smul_zero]).symm

theorem Cycle.read_active (h : Cycle G w) (a : Source V 2 1)
    (ha : i ≠ j ∧ 2 < a.val i + a.val j) :
    readPair (cycleTest G w) i j a.val = ∑ k, a.val k • w i j k := by
  rcases lt_or_gt_of_ne ha.1 with ht | ht
  · exact h.read_ordered a ⟨ht,ha.2⟩
  rw [read_flip, h.read_ordered a ⟨ht,by omega⟩]
  exact sum_congr rfl fun k _ ↦ by rw [h.flip i j]

theorem weighted_dot (f : V → P) (i : V) (x : ℕ) :
    (∑ k, (if k=i then x else 0) • f k) = x • f i := by
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp
  · intro j _ hj; simp [hj]

theorem Cycle.on_three (h : Cycle G w) (a : Source V 2 1) (ha : a.val i = 3) :
    row 2 (readPair (cycleTest G w)) a.val = 0 := by
  have hw := a.property.2
  obtain ⟨b,hi,hb,he⟩ := split_at (a := a.val) (n := 1) i (by omega)
  obtain ⟨k,hk⟩ := total_one hb
  have other (j l : V) (hjl : j ≠ l) (hj : j ≠ i) (hl : l ≠ i) :
      a.val j + a.val l ≤ 2 := by
    rw [he, Pi.add_apply, Pi.add_apply, dot_ne hj, dot_ne hl]
    have := pair_le_total b hjl
    omega
  rw [← star_row (read_flip _) _ i other]
  refine Eq.trans ?_ (h.boundary i k)
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j=i
  · subst j; simp [h.end_left]
  have hact : j ≠ i ∧ 2 < a.val i + a.val j := ⟨hj,by omega⟩
  rw [ite_eq_left hact, h.read_active a ⟨Ne.symm hj,hact.2⟩, he, hk]
  simp only [Pi.add_apply, add_smul, sum_add_distrib, dot, weighted_dot]
  rw [h.end_left, smul_zero, add_zero, one_smul, h.mid]

theorem Cycle.on_two (h : Cycle G w) (a : Source V 2 1) (ha : a.val i = 2) :
    row 2 (readPair (cycleTest G w)) a.val = 0 := by
  have hw := a.property.2
  obtain ⟨b,hi,hb,he⟩ := split_at (a := a.val) (n := 2) i (by omega)
  obtain ⟨j,k,hjk⟩ := total_two hb
  have other (j l : V) (hjl : j ≠ l) (hj : j ≠ i) (hl : l ≠ i) :
      a.val j + a.val l ≤ 2 := by
    rw [he, Pi.add_apply, Pi.add_apply, dot_ne hj, dot_ne hl,add_zero,add_zero]
    exact (pair_le_total b hjl).trans hb.le
  rw [← star_row (read_flip _) _ i other]
  have eq (l : V) :
      (if l ≠ i ∧ 2 < a.val i + a.val l then readPair (cycleTest G w) i l a.val else 0) =
      (if l=j then w i j k else 0) + (if l=k then w i k j else 0) := by
    by_cases hl : l=i
    · subst l
      have hj : i ≠ j := by
        intro hij; subst j
        rw [hjk, Pi.add_apply, dot_same] at hi
        omega
      have hk : i ≠ k := by
        intro hik; subst k
        rw [hjk, Pi.add_apply, dot_same] at hi
        omega
      simp [hj,hk]
    have hal : a.val l = dot j 1 l + dot k 1 l := by
      rw [he, hjk, Pi.add_apply, dot_ne hl, add_zero, Pi.add_apply]
    have heq (hact : 2 < a.val i + a.val l) :
        readPair (cycleTest G w) i l a.val = w i l j + w i l k := by
      rw [h.read_active a ⟨Ne.symm hl,hact⟩, he, hjk]
      simp only [Pi.add_apply, add_smul, sum_add_distrib, dot, weighted_dot]
      rw [h.end_left, smul_zero, add_zero, one_smul, one_smul]
    by_cases hlj : l=j
    · subst l
      rw [dot_same] at hal
      have hact : 2 < a.val i + a.val j := by omega
      rw [ite_eq_left (And.intro hl hact), heq hact, h.end_right, zero_add]
      by_cases h' : j=k
      · subst k; simp [h.end_right]
      simp [h']
    by_cases hlk : l=k
    · subst l
      rw [dot_same] at hal
      have hact : 2 < a.val i + a.val k := by omega
      rw [ite_eq_left (And.intro hl hact), heq hact, h.end_right, add_zero]
      simp [hlj]
    rw [dot_ne hlj,dot_ne hlk] at hal
    simp [hlj,hlk,ha,hal]
  rw [sum_congr rfl (fun l _ ↦ eq l), sum_add_distrib, Fintype.sum_ite_eq',
    Fintype.sum_ite_eq', h.mid i k j, h.double]

theorem Cycle.descends (h : Cycle G w) : Descends (cycleTest G w) := by
  apply (descends_iff _).mpr
  refine ⟨read_flip _,read_erase _,?_⟩
  intro a hp hw
  by_cases ha : ∃ i, 2 ≤ a i
  · obtain ⟨i,hi⟩ := ha
    have := hp i
    rcases (show a i = 2 ∨ a i = 3 by omega) with h2 | h3
    · exact h.on_two ⟨a,hp,hw⟩ (i := i) h2
    · exact h.on_three ⟨a,hp,hw⟩ (i := i) h3
  unfold row
  push Not at ha
  refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
  exact ite_eq_right (by have := ha i; have := ha j; omega)

end ChromaticSlice

end
end CommutingLifts
