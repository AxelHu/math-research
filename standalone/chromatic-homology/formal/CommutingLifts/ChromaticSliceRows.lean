module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Abel

/-!
# The integral edge-multiplication presentation in deficit coordinates
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticSlice

open Finset
open scoped Classical

variable {V P : Type*} [Fintype V] [LinearOrder V] [AddCommGroup P]
variable {N r : ℕ} {u : V → V → (V → ℕ) → P}

/-- One vertex deficit, as a vector on all vertices. -/
def dot (i : V) (s : ℕ) : V → ℕ := fun a ↦ if a = i then s else 0

omit [Fintype V] in
@[simp] theorem dot_same (i : V) (s : ℕ) : dot i s i = s := by simp [dot]

omit [Fintype V] in
theorem dot_ne {i j : V} (h : j ≠ i) (s : ℕ) : dot i s j = 0 := by simp [dot, h]

@[simp] theorem dot_total (i : V) (s : ℕ) : ∑ k, dot i s k = s := by simp [dot]

omit [LinearOrder V] in
theorem entry_le_total (a : V → ℕ) (j : V) : a j ≤ ∑ i, a i :=
  single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (mem_univ _)

theorem pair_le_total (a : V → ℕ) {i j : V} (h : i ≠ j) : a i + a j ≤ ∑ k, a k := by
  rw [← sum_pair (f := a) h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ Nat.zero_le _

/-- Unordered edges are counted once. For a column indexed by the deficits
`a`, the multiplication is nonzero exactly when the pair sum exceeds `N`.
The answer at an active pair is independent of its two individual entries. -/
def row (N : ℕ) (u : V → V → (V → ℕ) → P) (a : V → ℕ) : P :=
  ∑ i, ∑ j, if i < j ∧ N < a i + a j then u i j a else 0

/-- Solutions of the first differential's transpose with arbitrary values.
Use zero on absent edges. Here `m = N+2` and the internal degree is
`(m-1)(v-2)+1+r`. Exterior deficits sum to at most `N-r`. -/
structure Relations (N r : ℕ) (u : V → V → (V → ℕ) → P) : Prop where
  flip (i j : V) (a : V → ℕ) : u i j a = u j i a
  erase (i j : V) (a : V → ℕ) (s t : ℕ) :
    u i j (a + dot i s + dot j t) = u i j a
  eqn (a : V → ℕ) (hp : ∀ i, a i ≤ N+1) (hw : (∑ i, a i) + r = 2*N+1) :
    row N u a = 0

/-- A column whose active pairs all contain `i`. -/
theorem star_row (hf : ∀ i j b, u i j b = u j i b) (a : V → ℕ) (i : V)
    (hother : ∀ j k, j ≠ k → j ≠ i → k ≠ i → a j + a k ≤ N) :
    (∑ j, if j ≠ i ∧ N < a i + a j then u i j a else 0) = row N u a := by
  let e (j k : V) := if j < k ∧ N < a j + a k then u j k a else 0
  have hsum : (∑ j, ∑ k, e j k) = ∑ j, (e i j + e j i) := by
    calc
      _ = ∑ j, ∑ k, ((if j = i then e i k else 0) + if k = i then e j i else 0) := by
        refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
        by_cases hj : j = i
        · subst j
          by_cases hk : k = i <;> simp [e, hk]
        by_cases hk : k = i
        · simp [hj, hk]
        simp only [ite_eq_right hj, ite_eq_right hk, add_zero]
        exact ite_eq_right fun h ↦ (not_lt.mpr (hother j k h.1.ne hj hk)) h.2
      _ = _ := by simp [sum_add_distrib, sum_ite_irrel]
  have he (j : V) :
      (if j ≠ i ∧ N < a i + a j then u i j a else 0) = e i j + e j i := by
    rcases lt_trichotomy i j with hj | hj | hj
    · simp [e, hj, hj.ne', hj.not_gt]
    · subst j; simp [e]
    · simp [e, hj, hj.ne, hj.not_gt, hf i j, Nat.add_comm (a i) (a j)]
  rw [sum_congr rfl (fun j _ ↦ he j), ← hsum]
  rfl

theorem Relations.star (hu : Relations N r u) (a : V → ℕ) (i : V)
    (hp : ∀ k, a k ≤ N+1) (hw : (∑ k, a k) + r = 2*N+1)
    (hother : ∀ j k, j ≠ k → j ≠ i → k ≠ i → a j + a k ≤ N) :
    (∑ j, if j ≠ i ∧ N < a i + a j then u i j a else 0) = 0 := by
  exact (star_row hu.flip a i hother).trans (hu.eqn a hp hw)

/-- Test the generator with exterior deficits `b` by completing the two
endpoints. All edges other than `ij` which can enter are controlled
by the single inequality `N < s + b k`. -/
theorem Relations.test (hu : Relations N r u) {i j : V} (hij : i ≠ j)
    {b : V → ℕ} (hi : b i = 0) (hj : b j = 0)
    {s t : ℕ} (hs : s ≤ N) (ht : ∀ k, t + b k ≤ N)
    (hpair : N < s+t) (hw : (∑ k, b k) + s+t+r = 2*N+1) :
    u i j b + (∑ k, if N < s + b k then u i k (b + dot j t) else 0) = 0 := by
  let a := b + dot i s + dot j t
  have hai : a i = s := by simp [a, hi, dot_ne hij]
  have haj : a j = t := by simp [a, hj, dot_ne hij.symm]
  have hak {k} (hki : k ≠ i) (hkj : k ≠ j) : a k = b k := by
    simp [a, dot_ne hki, dot_ne hkj]
  have hwt : (∑ k, a k) + r = 2*N+1 := by
    simpa [a, sum_add_distrib] using hw
  have hbd (k) : a k ≤ N+1 := by
    by_cases h : k = i
    · rw [h, hai]; omega
    by_cases h' : k = j
    · rw [h', haj]; have := ht j; omega
    rw [hak h h']; have := ht k; omega
  have hoth (k l) (hkl : k ≠ l) (hki : k ≠ i) (hli : l ≠ i) : a k + a l ≤ N := by
    by_cases hkj : k = j
    · subst k; rw [haj, hak hli hkl.symm]; exact ht l
    by_cases hlj : l = j
    · subst l; rw [hak hki hkj, haj, add_comm]; exact ht k
    rw [hak hki hkj, hak hli hlj]
    have := pair_le_total b hkl
    omega
  refine Eq.trans ?_ (hu.star a i hbd hwt hoth)
  rw [← Fintype.sum_ite_eq' j (fun _ ↦ u i j b),
    ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  by_cases hki : k = i
  · subst k; simp [hij, hi, hs.not_gt]
  by_cases hkj : k = j
  · subst k
    have : u i j a = u i j b := hu.erase i j b s t
    simp [hij.symm, hj, hai, haj, hpair, this, hs.not_gt]
  have he : u i k a = u i k (b + dot j t) := by
    have h := hu.erase i k (b + dot j t) s 0
    have hz : dot k 0 = 0 := by ext; simp [dot]
    rw [hz, add_zero, add_right_comm] at h
    exact h
  simp [hkj, hki, hai, hak hki hkj, he]

end ChromaticSlice

end
end CommutingLifts
