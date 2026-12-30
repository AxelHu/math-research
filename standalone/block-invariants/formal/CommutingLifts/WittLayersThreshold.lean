module
public import CommutingLifts.WittLayersUnits

/-!
# Minimal floor costs and the coefficient field degree
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittLayers

open Finset
open scoped Classical

namespace Sample

variable {P Q x y : ℕ} {l : List ℕ}

structure Top (Q P x : ℕ) where
  pos : 0 < Q
  bound : Q ≤ P
  top : eligible Q P x

namespace Top

variable (t : Top Q P x)
include t

theorem positive : 0 < P / x :=
  Nat.div_pos ((Nat.le_of_dvd t.pos t.top.2.1).trans t.bound) (by have := t.top.1; omega)

theorem strict (hy : eligible Q P y ∧ y ≤ x) {z : ℕ} (hz : z ≠ 0)
    (h : ¬(y = x ∧ z = 1)) : P / x < cost P y z := by
  have hy0 : 0 < y := by have := hy.1.1; omega
  rcases hy.2.eq_or_lt with he | hl
  · subst y
    exact unit_lt hy0 ((Nat.le_of_dvd t.pos hy.1.2.1).trans t.bound) (by omega)
  exact (separation t.pos t.bound hy.1.2.1 t.top.2.1 hy0 hl).trans_le
    (unit_le (Nat.pos_of_ne_zero hz))

omit t in
theorem vanish (hl : ∀ y ∈ l, eligible Q P y ∧ y ≤ x) (f : ℕ → ℕ → ℕ)
    (hf : ∀ s d, s * (P/x) ≤ d → f s d = 0) : tally P l f = 0 := by
  induction l generalizing f with
  | nil => exact hf _ _ (by simp)
  | cons y l ih =>
    have hy := hl y (by simp)
    have hy0 : 0 < y := by have := hy.1.1; omega
    rw [tally]
    refine sum_eq_zero fun z _ => ih (fun q h => hl q (by simp [h])) _ ?_
    intro s d hd
    apply hf
    by_cases hz : z = 0
    · simpa [hz, inc, cost] using hd
    have hm := (Nat.div_le_div_left (a := P) hy.2 hy0).trans (unit_le (Nat.pos_of_ne_zero hz))
    simpa [inc, hz, Nat.succ_mul] using Nat.add_le_add hd hm

theorem minimum (hl : ∀ y ∈ l, eligible Q P y ∧ y ≤ x) (r : ℕ) (f : ℕ → ℕ → ℕ)
    (hf : ∀ s d, s * (P/x) ≤ d →
      f s d = if s = r ∧ d = r * (P/x) then 1 else 0) :
    tally P l f = (l.count x).choose r := by
  induction l generalizing f r with
  | nil =>
    rw [tally, hf 0 0 (by simp)]
    cases r <;> simp
  | cons y l ih =>
    have hy := hl y (by simp)
    have ht : ∀ q ∈ l, eligible Q P q ∧ q ≤ x := fun q h => hl q (by simp [h])
    have skip (z : ℕ) (hz : z ≠ 0) (h : ¬(y = x ∧ z = 1)) :
        tally P l (fun s d => f (s + inc z) (d + cost P y z)) = 0 := by
      have hgt := t.strict hy hz h
      apply vanish ht
      intro s d hd
      have hne : (s + inc z) * (P/x) < d + cost P y z := by
        simp only [inc, hz, ite_false, Nat.succ_mul]
        omega
      rw [hf _ _ hne.le]
      split
      · next h => exact ((h.1 ▸ hne : r * (P/x) < d + cost P y z).ne h.2.symm).elim
      · rfl
    rw [tally, ← add_sum_erase _ _ (zero_slot P y)]
    have hbase : tally P l (fun s d => f (s + inc 0) (d + cost P y 0)) =
        (l.count x).choose r := by simpa [inc, cost] using ih ht r f hf
    rw [hbase]
    by_cases he : y = x
    · subst y
      have h1 : 1 ∈ slots P x := by
        have hx0 : 0 < x := by have := t.top.1; omega
        simp [slots, t.top.2.2, hx0]
      rw [sum_eq_single_of_mem 1 (mem_erase.mpr ⟨one_ne_zero, h1⟩)]
      · simp only [inc, one_ne_zero, ite_false, cost, mul_one, List.count_cons_self]
        cases r with
        | zero =>
          rw [vanish ht, add_zero, Nat.choose_zero_right, Nat.choose_zero_right]
          intro s d hd
          rw [hf _ _ (by rw [Nat.succ_mul]; omega)]
          simp
        | succ r =>
          rw [Nat.choose_succ_succ, add_comm, ih ht r (fun s d => f (s+1) (d + P/x))]
          intro s d hd
          rw [hf _ _ (by rw [Nat.succ_mul]; omega)]
          simp [Nat.succ_mul]
      intro z hz hz1
      exact skip z (mem_erase.mp hz).1 (by simp [hz1])
    · rw [List.count_cons_of_ne he, sum_eq_zero, add_zero]
      intro z hz
      exact skip z (mem_erase.mp hz).1 (by simp [he])

end Top

end Sample

end WittLayers

end
end CommutingLifts
