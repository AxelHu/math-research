module
public import CommutingLifts.ModularDefectSchur

/-!
# Reading a tableau from the largest entry down and detecting its first obstruction
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Equiv Cumulants Cumulants.Alternant

namespace Tableau

variable {n m : ℕ} {lam : Fin m → ℕ}
    {w u : Fin n → Fin m} {σ : Perm (Fin m)}
    {c : Fin n} {a b : Fin m} {S : Finset (Fin n × Fin n)}


/-- Number of occurrences of each row among the first t letters. -/
def removed (w : Fin n → Fin m) (t : ℕ) (i : Fin m) :=
  ∑ x : Fin n, if x.val < t ∧ w x = i then 1 else 0

theorem removed_zero (i : Fin m) : removed w 0 i = 0 := by
  simp [removed]

theorem removed_full (i : Fin m) : removed w n i = freq w i := by
  unfold removed freq
  apply sum_congr rfl
  intro x _
  by_cases hx : w x = i <;> simp [hx]

theorem removed_next (c : Fin n) (i : Fin m) :
    removed w (c.val + 1) i = removed w c.val i + if w c = i then 1 else 0 := by
  have e (x : Fin n) :
      (if x.val < c.val+1 ∧ w x = i then 1 else 0 : ℕ) =
      (if x.val < c.val ∧ w x = i then 1 else 0) +
        if x = c then (if w c = i then 1 else 0) else 0 := by
    by_cases h : x = c
    · simp [h]
    · have : x.val < c.val+1 ↔ x.val < c.val := by omega
      simp [h,this]
  unfold removed
  simp_rw [e]
  rw [sum_add_distrib]
  simp

/-- The current shape lam minus the letters read so far is weakly decreasing.
We allow signed endpoints until we identify the surviving permutations. -/
def Ordered (lam : Fin m → ℕ) (w : Fin n → Fin m) (t : ℕ) : Prop :=
  ∀ i j : Fin m, i < j → removed w t i + lam j ≤ removed w t j + lam i

def Good (lam : Fin m → ℕ) (w : Fin n → Fin m) : Prop :=
  ∀ t ≤ n, Ordered lam w t

structure Fault (lam : Fin m → ℕ) (w : Fin n → Fin m) (c : Fin n) (a b : Fin m) : Prop where
  prior : ∀ t ≤ c.val, Ordered lam w t
  letter : w c = a
  next : a.val + 1 = b.val
  equal : removed w c.val a + lam b = removed w c.val b + lam a

theorem Fault.fails (h : Fault lam w c a b) : ¬Ordered lam w (c.val+1) := by
  intro he
  have g := he a b (by have := h.next; omega)
  have hn : a ≠ b := by have := h.next; omega
  simp only [removed_next,h.letter,hn,ite_true,ite_false] at g
  have := h.equal
  omega

theorem Fault.bad (h : Fault lam w c a b) : ¬Good lam w :=
  fun g => h.fails (g _ c.isLt)

theorem Fault.unique (h : Fault lam w c a b) {z : Fin n} {i j : Fin m}
    (k : Fault lam w z i j) : c = z ∧ a = i ∧ b = j := by
  have hcz : ¬ c.val+1 ≤ z.val := fun e => h.fails (k.prior _ e)
  have hzc : ¬ z.val+1 ≤ c.val := fun e => k.fails (h.prior _ e)
  have eq : c = z := by omega
  subst z
  have ei := h.letter.symm.trans k.letter
  have := h.next
  have := k.next
  exact ⟨rfl,ei,by omega⟩

theorem first_fault (ha : Antitone lam) (h : ¬Good lam w) :
    ∃ c a b, Fault lam w c a b := by
  unfold Good at h
  push Not at h
  let t := Nat.find h
  have ht : t ≤ n ∧ ¬Ordered lam w t := Nat.find_spec h
  have ht0 : t ≠ 0 := by
    intro e
    apply ht.2
    intro i j hij
    simpa [e,removed_zero] using ha hij.le
  let c : Fin n := ⟨t-1,by omega⟩
  have hc : c.val+1 = t := by simp only [c]; omega
  have prior : ∀ r ≤ c.val, Ordered lam w r := by
    intro r hr
    by_contra hn
    have : t ≤ r := Nat.find_min' h ⟨by omega,hn⟩
    omega
  have bad : ¬Ordered lam w (c.val+1) := hc.symm ▸ ht.2
  unfold Ordered at bad
  push Not at bad
  obtain ⟨a,j,haj,violation⟩ := bad
  have weak := prior _ le_rfl a j haj
  rw [removed_next,removed_next] at violation
  have letter : w c = a := by split_ifs at violation <;> first | assumption | omega
  let b : Fin m := ⟨a.val+1,by omega⟩
  have hb : a.val+1 = b.val := rfl
  refine ⟨c,a,b,prior,letter,hb,?_⟩
  have ab := prior _ le_rfl a b (by omega)
  have bj : removed w c.val b + lam j ≤ removed w c.val j + lam b := by
    rcases lt_or_eq_of_le (show b ≤ j by omega) with h|h
    · exact prior _ le_rfl _ _ h
    · rw [h]
  split_ifs at violation <;> omega

end Tableau

end ModularDefect

end
end CommutingLifts
