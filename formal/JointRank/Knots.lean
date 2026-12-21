import JointRank.Grid

/-!
# Explicit first optimal cut for real widths

The cut is either zero, the endpoint, or an input width. The proof uses
only a finite set of breakpoints and also covers an empty family of inputs.
-/

open Finset

noncomputable section

namespace JointRank

variable {I O A : Type*} [Fintype I] [Fintype O] [Fintype A]

/-- Endpoints with a positive incoming marginal, together with zero. -/
def candidates (l : I → ℝ) (t L : ℝ) : Finset ℝ :=
  insert 0 ((insert L (univ.image l)).filter (fun x => x ≤ L ∧ (realLost l x : ℝ) < t))

theorem candidates_nonempty (l : I → ℝ) (t L : ℝ) : (candidates l t L).Nonempty :=
  ⟨0, mem_insert_self _ _⟩

def realCut (l : I → ℝ) (t L : ℝ) : ℝ :=
  (candidates l t L).sup' (candidates_nonempty l t L) id

theorem realCut_nonneg (l : I → ℝ) (t L : ℝ) : 0 ≤ realCut l t L :=
  le_sup' (s := candidates l t L) id (mem_insert_self _ _)

theorem realCut_le (l : I → ℝ) (t : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    realCut l t L ≤ L := by
  apply (sup'_le_iff _ _).mpr
  intro x hx
  rcases mem_insert.mp hx with h | h
  · exact h.le.trans hL
  · exact (mem_filter.mp h).2.1

theorem realCut_mem (l : I → ℝ) (t L : ℝ) : realCut l t L ∈ candidates l t L := by
  obtain ⟨x, hx, he⟩ := exists_mem_eq_sup' (candidates_nonempty l t L) id
  rw [realCut, he]
  exact hx

theorem realCut_cases (l : I → ℝ) (t L : ℝ) :
    realCut l t L = 0 ∨ realCut l t L = L ∨ ∃ i, realCut l t L = l i := by
  rcases mem_insert.mp (realCut_mem l t L) with h | h
  · exact Or.inl h
  right
  rcases mem_insert.mp (mem_filter.mp h).1 with h' | h'
  · exact Or.inl h'
  obtain ⟨i, _, hi⟩ := mem_image.mp h'
  exact Or.inr ⟨i, hi.symm⟩

theorem left_slope (l : I → ℝ) (t L : ℝ) (hp : 0 < realCut l t L) :
    (realLost l (realCut l t L) : ℝ) < t := by
  have h := (mem_insert.mp (realCut_mem l t L)).resolve_left hp.ne'
  exact (mem_filter.mp h).2.2

/-- The count with non-strict inequality is the outgoing left tail. -/
def past (l : I → ℝ) (x : ℝ) : ℕ := (univ.filter (fun i => l i ≤ x)).card

theorem right_slope (l : I → ℝ) (t L : ℝ) (hp : realCut l t L < L) :
    t ≤ past l (realCut l t L) := by
  let S := (insert L (univ.image l)).filter (fun y => realCut l t L < y)
  have hs : S.Nonempty := ⟨L, mem_filter.mpr ⟨mem_insert_self _ _, hp⟩⟩
  obtain ⟨y, hy, he⟩ := exists_mem_eq_inf' hs id
  have hmin : ∀ z ∈ S, y ≤ z := by
    intro z hz
    have hx : S.inf' hs id ≤ z := inf'_le id hz
    rw [he] at hx
    exact hx
  have hyL := hmin L (mem_filter.mpr ⟨mem_insert_self _ _, hp⟩)
  have hcount : realLost l y ≤ past l (realCut l t L) := by
    apply card_le_card
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, le_of_not_gt ?_⟩
    intro hc
    have his : l i ∈ S := mem_filter.mpr
      ⟨mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)), hc⟩
    exact (not_lt.mpr (hmin _ his)) (mem_filter.mp hi).2
  by_contra! ht
  have hlt := lt_of_le_of_lt (Nat.cast_le.mpr hcount) ht
  have hyc : y ∈ candidates l t L :=
    mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hy).1, hyL, hlt⟩)
  have hle : y ≤ realCut l t L := le_sup' id hyc
  exact (not_lt.mpr hle) (mem_filter.mp hy).2

theorem realCut_spec (l : I → ℝ) (t : ℝ) {x L : ℝ} (hx : 0 < x) (hxL : x ≤ L) :
    x ≤ realCut l t L ↔ (realLost l x : ℝ) < t := by
  constructor
  · intro hx'
    have hc : realLost l x ≤ realLost l (realCut l t L) := by
      exact card_le_card (fun i hi => mem_filter.mpr
        ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hi).2 hx'⟩)
    exact lt_of_le_of_lt (Nat.cast_le.mpr hc) (left_slope l t L (hx.trans_le hx'))
  · intro ht
    by_contra! hlt
    have hc : past l (realCut l t L) ≤ realLost l x := by
      exact card_le_card (fun i hi => mem_filter.mpr
        ⟨mem_univ _, lt_of_le_of_lt (mem_filter.mp hi).2 hlt⟩)
    exact (not_lt.mpr ((right_slope l t L (hlt.trans_le hxL)).trans
      (Nat.cast_le.mpr hc))) ht

private theorem hinges_upper (l : I → ℝ) (x y : ℝ) :
    (∑ i, max (y - l i) 0) - (∑ i, max (x - l i) 0) ≤
      realLost l y * (y - x) := by
  rw [← sum_sub_distrib, realLost, realRemoved, ← nsmul_eq_mul, ← sum_const, sum_filter]
  apply sum_le_sum
  intro i _
  by_cases hi : l i < y
  · rw [if_pos hi, max_eq_left (sub_nonneg.mpr hi.le)]
    linarith [le_max_left (x - l i) 0]
  · rw [if_neg hi, max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))]
    exact sub_nonpos.mpr (le_max_right _ _)

private theorem hinges_lower (l : I → ℝ) (x y : ℝ) :
    past l x * (y - x) ≤
      (∑ i, max (y - l i) 0) - (∑ i, max (x - l i) 0) := by
  rw [← sum_sub_distrib, past, ← nsmul_eq_mul, ← sum_const, sum_filter]
  apply sum_le_sum
  intro i _
  by_cases hi : l i ≤ x
  · rw [if_pos hi, max_eq_left (sub_nonneg.mpr hi)]
    linarith [le_max_left (y - l i) 0]
  · rw [if_neg hi, max_eq_right (sub_nonpos.mpr ((lt_of_not_ge hi).le)), sub_zero]
    exact le_max_right _ _

/-- At a strictly earlier cut the value is strictly smaller. -/
theorem realPaid_lt_cut (l : I → ℝ) (m : O → ℝ) (t : ℝ) (s u : A → ℝ)
    {h L : ℝ} (hh : 0 ≤ h) (hcut : h < realCut l t L) :
    realPaid l m t s u L h < realPaid l m t s u L (realCut l t L) := by
  have hp := mul_lt_mul_of_pos_right (left_slope l t L (hh.trans_lt hcut))
    (sub_pos.mpr hcut)
  have hdiff := (hinges_upper l h (realCut l t L)).trans_lt hp
  unfold realPaid
  linarith

/-- This finite choice maximizes the paid expression on the full real interval. -/
theorem realPaid_le_cut (l : I → ℝ) (m : O → ℝ) (t : ℝ) (s u : A → ℝ)
    {h L : ℝ} (hh : h ∈ Set.Icc 0 L) :
    realPaid l m t s u L h ≤ realPaid l m t s u L (realCut l t L) := by
  rcases lt_trichotomy h (realCut l t L) with hlt | he | hgt
  · exact (realPaid_lt_cut l m t s u hh.1 hlt).le
  · rw [he]
  · have hp := mul_le_mul_of_nonneg_right (right_slope l t L (hgt.trans_le hh.2))
      (sub_nonneg.mpr hgt.le)
    have hdiff := hp.trans (hinges_lower l (realCut l t L) h)
    unfold realPaid
    linarith

/-- The first optimal cut commutes exactly with taking floors. -/
theorem grid_cut {l : I → ℝ} (t : ℝ) (N : ℕ) (hl : ∀ i, 0 ≤ l i) :
    cut (grid l) t N = ⌊realCut l t N⌋₊ := by
  have hN := realCut_le l t (L := N) (Nat.cast_nonneg _)
  have hnon := realCut_nonneg l t N
  rw [← card_range (cut _ _ _), ← card_range ⌊realCut l t N⌋₊]
  congr 1
  rw [range_cut]
  ext k
  simp only [mem_filter, mem_range]
  by_cases hk : k < N
  · have hc := lost_add_remaining (grid l) (k + 1)
    rw [grid_lost hl] at hc
    have hc' : (realLost l (k + 1 : ℕ) : ℝ) + remaining (grid l) (k + 1) =
        Fintype.card I := by exact_mod_cast hc
    have hk' : ((k + 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr hk
    have hx : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have he : k < ⌊realCut l t N⌋₊ ↔ ((k + 1 : ℕ) : ℝ) ≤ realCut l t N := by
      simpa only [not_lt, Nat.succ_le_iff] using
        not_congr (Nat.floor_lt (n := k + 1) hnon)
    rw [and_iff_right hk, he, realCut_spec l t hx hk', increment]
    constructor <;> intro h <;> linarith
  · have hkn := not_lt.mpr ((Nat.floor_le_of_le hN).trans (le_of_not_gt hk))
    simp [hk, hkn]

end JointRank
