import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Deleting sheets and the strict collision inequality

The weights count twice the pairwise collision degrees, as in Section 4
of preprint #180. The double sum counts ordered pairs. For the geometric
application the diagonal entries are zero. The proof uses only symmetry,
nonnegativity and constant row sums.
-/

set_option autoImplicit false

namespace NonicTraces

open Finset

variable {ι : Type*}

def crossWeight (c : ι → ι → ℕ) (s t : Finset ι) : ℕ :=
  ∑ i ∈ s, ∑ j ∈ t, c i j

lemma cross_symmetric (c : ι → ι → ℕ) (hc : ∀ i j, c i j = c j i)
    (s t : Finset ι) : crossWeight c s t = crossWeight c t s := by
  unfold crossWeight
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  exact hc _ _

lemma cross_rows (c : ι → ι → ℕ) {s t : Finset ι} {D : ℕ}
    (hs : s ⊆ t) (hrow : ∀ i ∈ t, (∑ j ∈ t, c i j) = D) :
    crossWeight c s t = s.card * D := by
  calc
    _ = ∑ _i ∈ s, D := sum_congr rfl fun i hi => hrow i (hs hi)
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul]

variable [DecidableEq ι]

lemma cross_split (c : ι → ι → ℕ) {s t : Finset ι} (hs : s ⊆ t) (u : Finset ι) :
    crossWeight c (t \ s) u + crossWeight c s u = crossWeight c t u := by
  unfold crossWeight
  exact sum_sdiff hs

/-- The internal weights of the deleted sheets are the exact slack in the
degree bound. No transitivity on unordered pairs is required. -/
theorem collision_balance (c : ι → ι → ℕ) (hc : ∀ i j, c i j = c j i)
    {s t : Finset ι} {D : ℕ} (hs : s ⊆ t)
    (hrow : ∀ i ∈ t, (∑ j ∈ t, c i j) = D) :
    crossWeight c s s + t.card * D =
      2 * s.card * D + crossWeight c (t \ s) (t \ s) := by
  have full := cross_split c hs t
  have inside := cross_split c hs s
  have outside := cross_split c hs (t \ s)
  rw [cross_rows c hs hrow, cross_rows c (Subset.refl t) hrow] at full
  rw [cross_symmetric c hc t s, cross_rows c hs hrow] at inside
  rw [cross_symmetric c hc s (t \ s), cross_symmetric c hc t (t \ s)] at outside
  rw [mul_assoc]
  omega

/-- The geometric degree test after clearing the degree of the splitting cover.
Here N = t.card, H is the degree of that cover and R is the discriminant
degree of the pencil. -/
theorem collision_exclusion (c : ι → ι → ℕ) (hc : ∀ i j, c i j = c j i)
    {s t : Finset ι} {D m H R : ℕ} (hs : s ⊆ t)
    (hrow : ∀ i ∈ t, (∑ j ∈ t, c i j) = D)
    (hdegree : t.card * D = 2 * H * R) (hH : 0 < H)
    (hgap : m * s.card + R * t.card < R * (2 * s.card)) :
    2 * H * m * s.card < t.card * crossWeight c s s := by
  have hbalance := collision_balance c hc hs hrow
  have hlower : 2 * s.card * D ≤ crossWeight c s s + t.card * D := by
    rw [hbalance]
    exact Nat.le_add_right _ _
  have hlt : 2 * H * m * s.card + t.card * (t.card * D) <
      t.card * crossWeight c s s + t.card * (t.card * D) := by
    calc
      _ = 2 * H * (m * s.card + R * t.card) := by rw [hdegree]; ring
      _ < 2 * H * (R * (2 * s.card)) :=
        Nat.mul_lt_mul_of_pos_left hgap (by omega)
      _ = t.card * (2 * s.card * D) := by
        rw [← mul_assoc (2 * H) R, ← hdegree]
        ring
      _ ≤ t.card * (crossWeight c s s + t.card * D) :=
        Nat.mul_le_mul_left _ hlower
      _ = _ := by rw [mul_add]
  omega

/-- For N = G - 1 and j = ceil(e/4) - 1 the retained size is q = N - j.
This form avoids any truncated subtraction in the strict inequality. -/
lemma strict_gap (N q j e m : ℕ) (hN : q + j = N)
    (he : 4 * j < e) (hm : m + e = 4 * N) (hq : 4 * (j * j) < q) :
    m * q + 4 * N * N < 4 * N * (2 * q) := by
  have core : 4 * N * j < e * q := by
    calc
      _ = 4 * j * q + 4 * (j * j) := by rw [← hN]; ring
      _ < 4 * j * q + q := Nat.add_lt_add_left hq _
      _ = (4 * j + 1) * q := by ring
      _ ≤ e * q := Nat.mul_le_mul_right q he
  calc
    _ = m * q + 4 * N * q + 4 * N * j := by rw [← hN]; ring
    _ < m * q + 4 * N * q + e * q := Nat.add_lt_add_left core _
    _ = (m + e) * q + 4 * N * q := by ring
    _ = _ := by rw [hm]; ring

/-- A convenient exact product formula for twice the plane genus. -/
lemma twice_genus (e : ℕ) (he : 2 ≤ e) :
    2 * ((e - 1) * (e - 2) / 2) = (e - 1) * (e - 2) := by
  have even : Even ((e - 1) * (e - 2)) := by
    by_cases h : (e - 1) % 2 = 0
    · refine ⟨((e - 1) / 2) * (e - 2), ?_⟩
      rw [← two_mul, ← mul_assoc, show 2 * ((e - 1) / 2) = e - 1 by omega]
    · refine ⟨(e - 1) * ((e - 2) / 2), ?_⟩
      rw [← two_mul, mul_left_comm, show 2 * ((e - 2) / 2) = e - 2 by omega]
  exact Nat.two_mul_div_two_of_even even

/-- Numerical hypotheses for the pencil bound, simultaneously for every e ≥ 9.
The statement does not require e to be odd. -/
theorem plane_collision_gap (e : ℕ) (he : 9 ≤ e) :
    let G := (e - 1) * (e - 2) / 2
    let N := G - 1
    let q := G - (e + 3) / 4
    let m := e * (2 * e - 7)
    q ≤ G - 3 ∧ m * q + 4 * N * N < 4 * N * (2 * q) := by
  let G := (e - 1) * (e - 2) / 2
  let j := (e - 1) / 4
  let q := G - (e + 3) / 4
  have hprod : 2 * G = (e - 1) * (e - 2) := twice_genus e (by omega)
  have expanded : 2 * G + 3 * e = e * e + 2 := by
    rw [hprod]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ e)
    rw [hk, show 2 + k - 1 = k + 1 by omega, show 2 + k - 2 = k by omega]
    ring
  have hquarter : 4 * j + 1 ≤ e := by unfold j; omega
  have hbound : 16 * (j * j) + 8 * j + 1 ≤ e * e := by
    calc
      _ = (4 * j + 1) * (4 * j + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul hquarter hquarter
  have hlarge : 9 * e ≤ e * e := Nat.mul_le_mul_right e he
  have small : 4 * (j * j) < q := by unfold q; omega
  have hN : q + j = G - 1 := by unfold q j; omega
  have hm : e * (2 * e - 7) + e = 4 * (G - 1) := by
    have aux : e * (2 * e - 7) + 7 * e = 2 * (e * e) := by
      calc
        _ = e * (2 * e - 7 + 7) := by ring
        _ = _ := by rw [show 2 * e - 7 + 7 = 2 * e by omega]; ring
    omega
  exact ⟨by omega, strict_gap _ _ _ _ _ hN hquarter hm small⟩

/-- A pencil of degree G - 1 on a plane curve. The weight of every retained
subset at the cutoff is strictly larger than the available degree. -/
theorem plane_collision_exclusion (e : ℕ) (he : 9 ≤ e)
    (c : ι → ι → ℕ) (hc : ∀ i j, c i j = c j i)
    {s t : Finset ι} {D H : ℕ} (hs : s ⊆ t)
    (hrow : ∀ i ∈ t, (∑ j ∈ t, c i j) = D)
    (hdegree : t.card * D = 2 * H * (4 * t.card)) (hH : 0 < H)
    (ht : t.card = (e - 1) * (e - 2) / 2 - 1)
    (hq : s.card = (e - 1) * (e - 2) / 2 - (e + 3) / 4) :
    2 * H * (e * (2 * e - 7)) * s.card < t.card * crossWeight c s s := by
  apply collision_exclusion c hc hs hrow hdegree hH
  rw [ht, hq]
  exact (plane_collision_gap e he).2

theorem nonic_cutoff : 99 * 25 + 108 * 27 + 9 = 108 * (2 * 25) := by decide

end NonicTraces
