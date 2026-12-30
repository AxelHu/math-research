module
public import CommutingLifts.WittLayersPivot

/-!
# Subtracting the matched lengths recovers the full list of elementary divisors
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittLayers

open Finset
open scoped Classical

namespace Ray

variable {p : ℕ} {J : Type*} (Z : Ray p J)

theorem ht_mono : Monotone Z.ht := by
  intro i j h
  unfold ht
  split
  · exact min_le_min_right _ h
  · exact h

theorem level_iff (s h : ℕ) :
    h < Z.ht s ↔ h < s ∧ ∀ j, Z.r j ∣ Z.z j → h < Z.e j := by
  constructor
  · intro hh
    refine ⟨hh.trans_le (Z.ht_le _), fun j hj => ?_⟩
    exact hh.trans_le (Z.ht_stop s (show Z.stop (Z.e j) from ⟨j, hj, rfl⟩))
  · rintro ⟨hs, he⟩
    unfold ht
    split
    next ha =>
      obtain ⟨j, hj, hj'⟩ := Nat.find_spec ha
      exact lt_min hs (hj' ▸ he j hj)
    next => exact hs

/-- Number of length l columns which reach beyond the h-th power. -/
def count (h l m : ℕ) : ℕ := if h < l then m else 0

/-- At s, high columns have length ht(s+1), low columns have length
ht(s). The edge at s has length ht(s). -/
theorem stepCount (h s H L : ℕ) :
    count h (Z.ht (s+1)) H + count h (Z.ht s) L =
    count h (Z.ht s) (H+L) +
      (if h = s then count h (Z.ht (h+1)) H else 0) := by
  by_cases he : h = s
  · subst s
    have hn := (Z.ht_le h).not_gt
    simp [count, hn]
  · have hh : h < Z.ht (s+1) ↔ h < Z.ht s := by
      rw [Z.level_iff, Z.level_iff]
      exact and_congr_left fun _ => by omega
    simp only [count, hh, he, ite_false]
    split <;> omega

/-- The finite calculation. Terms with zero length also work at s=0. -/
theorem layers (h N : ℕ) (hn : h ≤ N) (H L : ℕ → ℕ) :
    (∑ s ∈ range (N+1), (count h (Z.ht (s+1)) (H s) + count h (Z.ht s) (L s))) =
    (∑ s ∈ range (N+1), count h (Z.ht s) (H s + L s)) +
      (if ∀ i, Z.r i ∣ Z.z i → h < Z.e i then H h else 0) := by
  simp_rw [Z.stepCount]
  rw [sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single h]
  · simp [count, Z.level_iff]
  · intro b _ hb
    rw [ite_eq_right (Ne.symm hb)]
  · exact fun hnot => (hnot (mem_range.mpr (by omega))).elim

variable [Fintype J] [DecidableEq J]

/-- All ray parameters are bounded at a fixed output degree. -/
theorem weight_bound (s n : ℕ) (I : Finset J) (hq : ∀ i, 0 < Z.exponent i)
    (hn : degree Z.exponent (weight p Z.z s) I ≤ n) (i : J) :
    weight p Z.z s i ≤ (n / 2 + 1) * Z.exponent i := by
  let a : J → ℕ := fun j =>
    (weight p Z.z s j - 1 + if j ∈ I then 1 else 0) / Z.exponent j
  have hs : a i ≤ ∑ j, a j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  change Fintype.card J - I.card + 2 * (∑ j, a j) ≤ n at hn
  have hi : a i < n / 2 + 1 := by omega
  unfold a at hi
  rw [Nat.div_lt_iff_lt_mul (hq i)] at hi
  omega

end Ray

end WittLayers

end
end CommutingLifts
