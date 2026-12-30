module
public import CommutingLifts.RectanglesTable

/-!
# Moving to dominated margins without increasing cost
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Rectangles

open Finset

variable {r c : ℕ} {target : Fin r → ℤ}

def headSum (f : Fin r → ℤ) (t : ℕ) : ℤ :=
  ∑ i : Fin r with i.val < t, f i

def dominates (f g : Fin r → ℤ) : Prop :=
  (∑ i, f i) = ∑ i, g i ∧ ∀ t, headSum g t ≤ headSum f t

theorem first_deficit {f : Fin r → ℤ} (hd : dominates f target) (hne : f ≠ target) :
    ∃ k : Fin r, f k < target k ∧ ∀ i, i < k → target i ≤ f i := by
  let s : Finset (Fin r) := univ.filter fun i => f i < target i
  have hs : s.Nonempty := by
    by_contra h
    have hle : ∀ i, target i ≤ f i := by
      intro i
      by_contra! hi
      exact h ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
    apply hne
    funext i
    apply le_antisymm _ (hle i)
    by_contra! hlt
    have := sum_lt_sum (s := univ) (fun j _ => hle j) ⟨i, mem_univ i, hlt⟩
    exact (ne_of_lt this) hd.1.symm
  refine ⟨s.min' hs, (mem_filter.mp (min'_mem s hs)).2, ?_⟩
  intro i hi
  by_contra! h
  exact (not_lt_of_ge (min'_le s i (mem_filter.mpr ⟨mem_univ _, h⟩))) hi

theorem prior_surplus {f : Fin r → ℤ} (hd : dominates f target)
    (k : Fin r) (hk : f k < target k) : ∃ i, i < k ∧ target i < f i := by
  by_contra! h
  have hlt : headSum f (k.val+1) < headSum target (k.val+1) := by
    apply sum_lt_sum _ ⟨k, mem_filter.mpr ⟨mem_univ _, by omega⟩, hk⟩
    intro i hi
    have hit := (mem_filter.mp hi).2
    rcases lt_or_eq_of_le (show i ≤ k by omega) with hi' | rfl
    · exact h i hi'
    · exact hk.le
  exact (not_lt_of_ge (hd.2 _)) hlt

theorem transfer_dom (M : Table r c) (hd : dominates (row M) target)
    {i k : Fin r} (hik : i < k) (hi : target i < row M i)
    (hprev : ∀ p, p < k → target p ≤ row M p) (j : Fin c) :
    dominates (row (transfer M i k j)) target := by
  constructor
  · rw [total, col_transfer, ← total]
    exact hd.1
  intro t
  by_cases hp : t ≤ k.val
  · apply sum_le_sum
    intro x hx
    have hxt := (mem_filter.mp hx).2
    rw [row_transfer, ite_eq_right (show x ≠ k by omega)]
    have hl := hprev x (by omega)
    by_cases he : x = i
    · subst x
      simp
      omega
    · rw [ite_eq_right he]
      omega
  · have he : headSum (row (transfer M i k j)) t = headSum (row M) t := by
      unfold headSum
      simp only [row_transfer, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_filter,
        mem_univ, true_and, show i.val < t by omega, show k.val < t by omega, ite_true]
      omega
    rw [he]
    exact hd.2 t


def remaining (M : Table r c) : ℕ :=
  (weighted M (fun i _ => (r : ℤ) - i.val)).toNat

theorem transfer_smaller (M : Table r c) (hm : positive M)
    {i k : Fin r} (hik : i < k) {j : Fin c} (hj : M k j < M i j) :
    remaining (transfer M i k j) < remaining M := by
  let w : Fin r → Fin c → ℤ := fun i _ => (r : ℤ) - i.val
  have hh := weighted_nonneg _ w (positive_transfer M hm hj) (fun i j => by unfold w; omega)
  unfold remaining
  unfold w at hh
  rw [weighted_transfer] at hh ⊢
  omega

/-- The current rows need not stay sorted. Only the target rows are ordered. -/
theorem realize_dominated (M : Table r c) (hm : positive M) (ht : Antitone target)
    (hd : dominates (row M) target) :
    ∃ A : Table r c, positive A ∧ row A = target ∧ col A = col M ∧ cost2 A ≤ cost2 M := by
  by_cases he : row M = target
  · exact ⟨M, hm, he, rfl, le_rfl⟩
  obtain ⟨k, hk, hprev⟩ := first_deficit hd he
  obtain ⟨i, hik, hi⟩ := prior_surplus hd k hk
  have hg : row M k < row M i := hk.trans_le (ht hik.le) |>.trans hi
  obtain ⟨j, _, hj⟩ := exists_lt_of_sum_lt (show ∑ u, M k u < ∑ u, M i u from hg)
  obtain ⟨A, ha, hr, hc, hcost⟩ :=
    realize_dominated _ (positive_transfer M hm hj) ht (transfer_dom M hd hik hi hprev j)
  exact ⟨A, ha, hr, hc.trans (col_transfer M i k j), hcost.trans (cost2_transfer M hj)⟩
termination_by remaining M
decreasing_by exact transfer_smaller M hm hik hj

end Rectangles

end
end CommutingLifts
