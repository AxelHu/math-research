import RealMultipliers.Windows
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Range

/-! A letter change can affect at most j starts of length-j windows, including
windows with multiple turns around a short word. No block hypothesis is needed. -/
namespace RealMultipliers.Blocks
open Finset
variable {α : Type*} {u v : List α} {i j n : ℕ}

theorem shift_sum (f : ℕ → ℕ) (n b : ℕ) :
    ∑ i ∈ range n, f ((i+b) % n) = ∑ i ∈ range n, f i := by
  induction b with
  | zero =>
    apply sum_congr rfl
    intro i hi
    rw [Nat.add_zero, Nat.mod_eq_of_lt (mem_range.mp hi)]
  | succ b ih =>
    have e := (sum_range_succ' (fun i => f ((i+b) % n)) n).symm.trans
      (sum_range_succ (fun i => f ((i+b) % n)) n)
    simp only [Nat.zero_add, Nat.add_mod_left, Nat.succ_add, Nat.add_succ] at e
    exact (Nat.add_right_cancel e).trans ih

theorem repeated_get (w : List α) (n : ℕ) (hi : i < w.length * n) :
    (copies w n)[i]? = w[i % w.length]? := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [copies]
    by_cases h : i < w.length
    · rw [List.getElem?_append_left h, Nat.mod_eq_of_lt h]
    · have hi' := Nat.le_of_not_gt h
      rw [Nat.mul_succ] at hi
      rw [List.getElem?_append_right hi', ih (show i - w.length < w.length * n by omega)]
      have he := Nat.add_mod_left w.length (i - w.length)
      rw [Nat.add_sub_of_le hi'] at he
      rw [he]

theorem starts_get (w z : List α) (hi : i < w.length) (j : ℕ) :
    (starts j w z)[i]? = some (((w ++ z).drop i).take j) := by
  rw [List.getElem?_eq_getElem (by simpa using hi), starts_at _ _ _ _ hi, List.drop_append_of_le_length hi.le]

theorem ordinary_initial (w : List α) (j : ℕ) :
    ordinary j w = (starts j w []).take (w.length + 1 - j) := by
  unfold ordinary
  induction w with
  | nil => simp [starts]
  | cons a w ih =>
    simp only [starts, List.filter_cons, List.append_nil, List.length_take, List.length_cons,
      beq_iff_eq]
    by_cases h : j ≤ w.length + 1
    · rw [if_pos (Nat.min_eq_left h), show w.length + 1 + 1 - j = w.length + 1 - j + 1 by
        omega, List.take_succ_cons, ih]
    · rw [if_neg (by omega), ih,
        show w.length + 1 - j = 0 by omega, show w.length + 1 + 1 - j = 0 by omega]
      simp

theorem ordinary_agree (he : u.length = v.length) (hi : i < u.length)
    (h : ∀ b < j, u[(i+b) % u.length]? = v[(i+b) % u.length]?) :
    (starts j u [])[i]? = (starts j v [])[i]? := by
  rw [starts_get _ _ hi, starts_get _ _ (he ▸ hi), List.append_nil, List.append_nil]
  apply congrArg some
  apply List.ext_getElem?
  intro b
  rw [List.getElem?_take, List.getElem?_take, List.getElem?_drop, List.getElem?_drop]
  by_cases hb : b < j
  · rw [if_pos hb, if_pos hb]
    by_cases hn : i+b < u.length
    · simpa only [Nat.mod_eq_of_lt hn] using h b hb
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rw [if_neg hb, if_neg hb]

theorem cyclic_agree (he : u.length = v.length) (hi : i < u.length)
    (h : ∀ b < j, u[(i+b) % u.length]? = v[(i+b) % u.length]?) :
    (cyclic j u)[i]? = (cyclic j v)[i]? := by
  unfold cyclic
  rw [starts_get _ _ hi, starts_get _ _ (he ▸ hi)]
  apply congrArg some
  apply List.ext_getElem?
  intro b
  rw [List.getElem?_take, List.getElem?_take, List.getElem?_drop, List.getElem?_drop]
  by_cases hb : b < j
  · rw [if_pos hb, if_pos hb]
    have hn : i + b < u.length * (j+1) := by
      rw [Nat.mul_succ]
      have hx : j ≤ u.length * j := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hn' : i + b < v.length * (j+1) := by rwa [← he]
    change (copies u (j+1))[i+b]? = (copies v (j+1))[i+b]?
    rw [repeated_get _ _ hn, repeated_get _ _ hn', ← he]
    exact h b hb
  · rw [if_neg hb, if_neg hb]

section Counting
variable [DecidableEq α]

/-- Hamming distance on equal-length lists. -/
def changes (u v : List α) : ℕ :=
  ∑ i ∈ range u.length, if u[i]? = v[i]? then 0 else 1

theorem changes_take (u v : List α) (n : ℕ) :
    changes (u.take n) (v.take n) ≤ changes u v := by
  unfold changes
  rw [List.length_take]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (min_le_right n u.length))
    (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro i hi
  have hh := lt_of_lt_of_le (mem_range.mp hi) (min_le_left _ _)
  rw [List.getElem?_take, List.getElem?_take, if_pos hh, if_pos hh]

theorem changes_by_offsets {x y : List (List α)} (hx : x.length = u.length)
    (h : ∀ i < u.length, (∀ b < j, u[(i+b) % u.length]? = v[(i+b) % u.length]?) →
      x[i]? = y[i]?) :
    changes x y ≤ j * changes u v := by
  let f : ℕ → ℕ := fun i => if u[i]? = v[i]? then 0 else 1
  unfold changes
  rw [hx]
  calc
    _ ≤ ∑ i ∈ range u.length, ∑ b ∈ range j, f ((i+b) % u.length) := by
      apply sum_le_sum
      intro i hi
      by_cases hh : ∀ b < j, u[(i+b) % u.length]? = v[(i+b) % u.length]?
      · rw [if_pos (h i (mem_range.mp hi) hh)]
        exact Nat.zero_le _
      · push Not at hh
        obtain ⟨b, hb, hb'⟩ := hh
        apply le_trans _ (single_le_sum (f := fun b => f ((i+b) % u.length))
          (fun _ _ => Nat.zero_le _) (mem_range.mpr hb))
        simp only [f, if_neg hb']
        split <;> omega
    _ = _ := by
      rw [sum_comm]
      have e : (∑ b ∈ range j, ∑ i ∈ range u.length, f ((i+b) % u.length)) =
          ∑ _b ∈ range j, ∑ i ∈ range u.length, f i :=
        sum_congr rfl (fun b _ => shift_sum f _ b)
      rw [e, sum_const, card_range]
      exact rfl

theorem longer_windows (he : u.length = v.length) (j : ℕ) :
    changes (ordinary j u) (ordinary j v) ≤ j * changes u v ∧
    changes (cyclic j u) (cyclic j v) ≤ j * changes u v := by
  constructor
  · rw [ordinary_initial u j, ordinary_initial v j, he]
    apply (changes_take _ _ _).trans
    exact changes_by_offsets (starts_length _ _ _) (fun _ hi h => ordinary_agree he hi h)
  · exact changes_by_offsets (starts_length _ _ _) (fun _ hi h => cyclic_agree he hi h)

end Counting
end RealMultipliers.Blocks
