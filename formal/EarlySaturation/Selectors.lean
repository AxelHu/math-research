import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic

/-! Deterministic parts of the assignment of simultaneous pulses. -/
namespace EarlySaturation

open Finset

/-- A positive displacement below the buffer goes to a strictly later rank. -/
theorem later {a h d q : ℕ} (hd : 0 < d) (hdq : d < q)
    (hh : q ≤ h) (ha : a % h ≤ h - q) :
    (a + d) % h = a % h + d ∧ a % h < (a + d) % h := by
  have bound : a % h + d < h := by omega
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show d < h by omega), Nat.mod_eq_of_lt bound]
  omega

/-- The only overlaps among translates of selector cubes have a common
departure or a common arrival. The last coordinate of the slot is parity. -/
theorem selector_overlap {ι : Type} [Fintype ι] [DecidableEq ι]
    (w v : ι → ℤ) (i j : ι)
    (parity : (∑ x, w x) % 2 = (∑ x, v x) % 2)
    (close : ∀ x,
      let gap : ℤ := 2 * w x + (if x = i then 1 else 0) -
        (2 * v x + (if x = j then 1 else 0))
      (-1 : ℤ) ≤ gap ∧ gap ≤ 1) :
    w = v ∨ ∀ x, w x + (if x = i then 1 else 0) =
      v x + (if x = j then 1 else 0) := by
  by_cases hij : i = j
  · subst j
    left
    funext x
    have h := close x
    dsimp only at h
    omega
  have rest (x : ι) (hi : x ≠ i) (hj : x ≠ j) : w x = v x := by
    have h := close x
    simp only [if_neg hi, if_neg hj] at h
    omega
  have split : ∀ x, v x - w x = (if x = i then v i - w i else 0) +
      (if x = j then v j - w j else 0) := by
    intro x
    by_cases hi : x = i
    · subst x
      simp [hij]
    by_cases hj : x = j
    · subst x
      simp [Ne.symm hij]
    simp [hi, hj, rest x hi hj]
  have eq : (∑ x, v x) - (∑ x, w x) = (v i - w i) + (v j - w j) := by
    rw [← Finset.sum_sub_distrib,
      Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => split x)]
    simp [Finset.sum_add_distrib]
  have hi := close i
  have hj := close j
  simp only [if_neg hij, if_neg (Ne.symm hij)] at hi hj
  by_cases he : w i = v i
  · left
    funext x
    have h := split x
    split_ifs at h <;> omega
  · right
    intro x
    have h := split x
    split_ifs at h ⊢ <;> omega

theorem equal_selector_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (w v : ι → ℤ) (i j : ι)
    (h : w = v ∨ ∀ x, w x + (if x = i then 1 else 0) =
      v x + (if x = j then 1 else 0)) :
    (∑ x, w x) = ∑ x, v x := by
  rcases h with h | h
  · rw [h]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => h x)
  simpa [Finset.sum_add_distrib] using hs

end EarlySaturation
