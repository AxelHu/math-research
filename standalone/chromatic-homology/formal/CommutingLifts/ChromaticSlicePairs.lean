module
public import CommutingLifts.ChromaticSliceMatrix

/-!
# Sums on three and four endpoints, without choosing an orientation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticSlice

open Finset
open scoped Classical

variable {V P : Type*} [Fintype V] [LinearOrder V] [AddCommGroup P]
variable {N r : ℕ} {u : V → V → (V → ℕ) → P}

omit [LinearOrder V] in
theorem sum_inside (s : Finset V) (a : V → P) (h : ∀ i, i ∉ s → a i = 0) :
    (∑ i, a i) = ∑ i ∈ s, a i :=
  (sum_subset (subset_univ s) fun i _ hi ↦ h i hi).symm

omit [LinearOrder V] in
theorem sum_inside_pair (s : Finset V) (d : V → V → P)
    (h : ∀ i j, d i j ≠ 0 → i ∈ s ∧ j ∈ s) :
    (∑ i, ∑ j, d i j) = ∑ i ∈ s, ∑ j ∈ s, d i j := by
  rw [sum_inside s (fun i ↦ ∑ j, d i j) (by
    intro i hi
    exact sum_eq_zero fun j _ ↦ by_contra fun hn ↦ hi (h i j hn).1)]
  exact sum_congr rfl fun i _ ↦ sum_inside s _ fun j hj ↦ by_contra fun hn ↦ hj (h i j hn).2

theorem sum_triangle {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (d : V → V → P) (hd : ∀ l, d l l = 0)
    (h : ∀ l m, d l m ≠ 0 → l ∈ ({i, j, k} : Finset V) ∧ m ∈ ({i, j, k} : Finset V)) :
    (∑ l, ∑ m, d l m) =
      (d i j + d j i) + (d i k + d k i) + (d j k + d k j) := by
  rw [sum_inside_pair _ _ h]
  simp [hij, hik, hjk, hd, sum_insert]
  abel

theorem sum_quad {i j k l : V} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (d : V → V → P) (hd : ∀ a, d a a = 0)
    (h : ∀ a b, d a b ≠ 0 →
      a ∈ ({i, j, k, l} : Finset V) ∧ b ∈ ({i, j, k, l} : Finset V)) :
    (∑ a, ∑ b, d a b) =
      (d i j + d j i + (d k l + d l k)) +
      (d i k + d k i + (d j l + d l j)) +
      (d i l + d l i + (d j k + d k j)) := by
  rw [sum_inside_pair _ _ h]
  simp [hij, hik, hil, hjk, hjl, hkl, hd, sum_insert]
  abel

/-- The ordered contribution to the row. -/
def contribution (N : ℕ) (u : V → V → (V → ℕ) → P) (a : V → ℕ) (i j : V) :=
  if i < j ∧ N < a i + a j then u i j a else 0

omit [Fintype V] in
theorem contribution_diag (N : ℕ) (u : V → V → (V → ℕ) → P) (a : V → ℕ) (l : V) :
    contribution N u a l l = 0 := by simp [contribution]

omit [Fintype V] in
theorem contribution_pair (h : ∀ i j a, u i j a = u j i a) (N : ℕ)
    (a : V → ℕ) {i j : V} (hij : i ≠ j) :
    contribution N u a i j + contribution N u a j i =
    if N < a i + a j then u i j a else 0 := by
  rcases lt_or_gt_of_ne hij with h' | h'
  · simp [contribution, h', h'.not_gt]
  · simp [contribution, h', h'.not_gt, h i j a, Nat.add_comm (a j) (a i)]

/-- A triangle column with no other active pair. -/
theorem Relations.triangle (hu : Relations N r u) (a : V → ℕ) {i j k : V}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hp : ∀ l, a l ≤ N+1) (hw : (∑ l, a l) + r = 2*N+1)
    (h1 : N < a i + a j) (h2 : N < a i + a k) (h3 : N < a j + a k)
    (h4 : ∀ l, l ∉ ({i,j,k} : Finset V) → ∀ m, l ≠ m → a l + a m ≤ N) :
    u i j a + u i k a + u j k a = 0 := by
  let d := contribution N u a
  have hs (l m) (hm : d l m ≠ 0) :
      l ∈ ({i,j,k} : Finset V) ∧ m ∈ ({i,j,k} : Finset V) := by
    have hh : l < m ∧ N < a l + a m := by
      by_contra hn
      exact hm (ite_eq_right hn)
    constructor
    · by_contra hl
      exact (h4 l hl m hh.1.ne).not_gt hh.2
    · by_contra hm'
      have := h4 m hm' l hh.1.ne'
      omega
  have he : (∑ l, ∑ m, d l m) = 0 := hu.eqn a hp hw
  rw [sum_triangle hij hik hjk d (contribution_diag _ _ _) hs] at he
  unfold d at he
  simpa only [contribution_pair hu.flip N a hij, contribution_pair hu.flip N a hik,
    contribution_pair hu.flip N a hjk, h1, h2, h3, ite_true] using he

end ChromaticSlice

end
end CommutingLifts
