import RealMultipliers.Mismatch

/-! Truncating all cyclic windows reduces the window length pointwise.
This remains true when either length exceeds the period. -/
namespace RealMultipliers.Blocks
open Finset
variable {α : Type*} {u v : List α} {j k n : ℕ}

@[simp] theorem cyclic_length (j : ℕ) (u : List α) : (cyclic j u).length = u.length :=
  starts_length _ _ _

theorem cyclic_full (u : List α) (j : ℕ) : ∀ b ∈ cyclic j u, b.length = j := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  rw [cyclic_length] at hi
  have h : j ≤ u.length * j := Nat.le_mul_of_pos_left _ (by omega)
  unfold cyclic
  refine (congrArg List.length (starts_at j u (copies u j) i hi)).trans ?_
  rw [List.length_take, List.length_append, copies_length]
  exact Nat.min_eq_left (by omega)

theorem starts_truncate (w z : List α) (hj : j ≤ k) :
    (starts k w z).map (List.take j) = starts j w z := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [starts, List.map_cons, List.take_take, Nat.min_eq_left hj, ih]

theorem cyclic_truncate (u : List α) (hj : j ≤ k) :
    (cyclic k u).map (List.take j) = cyclic j u := by
  unfold cyclic
  rw [starts_truncate _ _ hj]
  by_cases hu : u = []
  · subst u; rfl
  apply starts_congr
  have hlen : j ≤ (copies u j).length := by
    rw [copies_length]
    exact Nat.le_mul_of_pos_left _ (List.length_pos_of_ne_nil hu)
  have he : copies u k = copies u j ++ copies u (k-j) := by
    rw [← copies_add, Nat.add_sub_of_le hj]
  rw [he, List.take_append_of_le_length hlen]

section
variable [DecidableEq α]

theorem changes_cons (a b : α) (u v : List α) :
    changes (a :: u) (b :: v) = (if a = b then 0 else 1) + changes u v := by
  unfold changes
  rw [List.length_cons, sum_range_succ', Nat.add_comm]
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq]
  congr 1

theorem changes_le_length (u v : List α) : changes u v ≤ u.length := by
  unfold changes
  apply le_trans (b := ∑ _i ∈ range u.length, (1 : ℕ))
  · exact sum_le_sum fun _ _ => by split <;> omega
  · simp

theorem changes_eq_zero (he : u.length = v.length) (hc : changes u v = 0) : u = v := by
  induction u generalizing v with
  | nil => simpa using he.symm
  | cons a u ih =>
    cases v with
    | nil => simp at he
    | cons b v =>
      rw [changes_cons] at hc
      have hab : a = b := by split at hc <;> simp_all
      subst b
      rw [ih (by simpa using he) (by simpa using hc)]

theorem cyclic_changed (he : u.length = v.length) (j : ℕ) :
    changes (cyclic j u) (cyclic j v) ≤ min u.length (j * changes u v) :=
  le_min (by simpa only [cyclic_length] using changes_le_length (cyclic j u) (cyclic j v))
    (longer_windows he j).2

end
end RealMultipliers.Blocks
