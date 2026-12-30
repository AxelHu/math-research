module
public import CommutingLifts.ChromaticSliceRead

/-!
# Matching parity and the four-clique test
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticSlice

open Finset
open scoped Classical

variable {V P : Type*} [Fintype V] [LinearOrder V] [AddCommGroup P]
variable {N r : ℕ} {u : V → V → (V → ℕ) → P}
variable {G : Graph V}

omit [Fintype V] [LinearOrder V] in
theorem two_smul_odd {p : P} (hp : p+p=0) {a : ℕ} (ha : a%2 = 1) : a • p = p := by
  have he : a = 2*(a/2) + 1 := by omega
  calc
    _ = (2*(a/2) + 1) • p := congrArg (· • p) he
    _ = p := by rw [add_smul, mul_comm, mul_smul, two_smul, hp, smul_zero, one_smul, zero_add]

omit [Fintype V] [LinearOrder V] in
theorem parity_smul {p : P} (hp : p+p=0) {a b : ℕ} (h : a%2 = b%2) : a • p = b • p := by
  have he (x : ℕ) : x • p = (x%2) • p := by
    calc
      _ = (x/2*2 + x%2) • p := congrArg (· • p) (by omega : x = x/2*2 + x%2)
      _ = _ := by rw [add_smul, mul_smul, two_smul, hp, smul_zero, zero_add]
  exact (he _).trans (by rw [h, ← he])

private theorem matching {x y : ℕ} {p : P} (hp : p+p=0) (hn : N % 2 = 0)
    (h : x + y = 2*N) :
    (if N < x then x • p else 0) + (if N < y then y • p else 0) = x • p := by
  split <;> split
  · omega
  · simp
  · rw [zero_add]
    exact parity_smul hp (by omega)
  · rw [zero_add, parity_smul hp (b := 0) (by omega), zero_smul]

theorem quad_parity {x y z t : ℕ} {p : P} (hp : p+p=0) (hn : N % 2 = 0)
    (h : x + y + z + t = 2*N) :
    ((if N < x+y then (x+y) • p else 0) + (if N < z+t then (z+t) • p else 0)) +
    ((if N < x+z then (x+z) • p else 0) + (if N < y+t then (y+t) • p else 0)) +
    ((if N < x+t then (x+t) • p else 0) + (if N < y+z then (y+z) • p else 0)) = 0 := by
  rw [matching hp hn (x := x+y) (y := z+t) (by omega),
    matching hp hn (x := x+z) (y := y+t) (by omega),
    matching hp hn (x := x+t) (y := y+z) (by omega),
    ← add_smul, ← add_smul, parity_smul hp (b := 0) (by omega), zero_smul]

/-- Supported on `s` and a complete induced subgraph, respectively. -/
def On (s : Finset V) (a : V → ℕ) : Prop := ∀ l, l ∉ s → a l = 0

def Complete (G : Graph V) (s : Finset V) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → G i j

/-- Read the sum of the two outside deficits when the edge and all
positive deficits are in a specified four-set. -/
def quadTest (G : Graph V) (N : ℕ) (s : Finset V) (p : P) : Test G N 1 P :=
  Finsupp.linearCombination ℤ fun e ↦
    if e.i ∈ s ∧ e.j ∈ s ∧ On s e.b then (∑ k, e.b k) • p else 0

theorem quadTest_read (s : Finset V) (p : P) (e : Target G N 1) :
    readPair (quadTest G N s p) e.i e.j e.b =
      if e.i ∈ s ∧ e.j ∈ s ∧ On s e.b then (∑ k, e.b k) • p else 0 := by
  rw [read_generator, quadTest, Finsupp.linearCombination_single, one_smul]

omit [Fintype V] in
theorem on_cut {s : Finset V} {i j : V} {a : V → ℕ} (hi : i ∈ s) (hj : j ∈ s) :
    On s (cut i j a) ↔ On s a := by
  have he (l) (hl : l ∉ s) : cut i j a l = a l := by
    have hli : l ≠ i := fun h ↦ hl (h.symm ▸ hi)
    have hlj : l ≠ j := fun h ↦ hl (h.symm ▸ hj)
    simp [cut, hli, hlj]
  exact ⟨fun h l hl ↦ (he l hl).symm.trans (h l hl),
    fun h l hl ↦ (he l hl).trans (h l hl)⟩

theorem quadTest_column {p : P} (hp : p+p=0) {s : Finset V} (hs : Complete G s)
    (a : Source V N 1) :
    quadTest G N s p (first G N 1 (Finsupp.single a 1)) =
    if On s a.val then
      (∑ i ∈ s, ∑ j ∈ s, if i < j ∧ N < a.val i + a.val j then
          (a.val i + a.val j) • p else 0) else 0 := by
  rw [test_column, row]
  have he (i j : V) (h : i < j ∧ N < a.val i + a.val j) :
      readPair (quadTest G N s p) i j a.val =
      if i ∈ s ∧ j ∈ s ∧ On s a.val then (a.val i + a.val j) • p else 0 := by
    by_cases hg : G i j
    · rw [readPair, edgeVector_active a h hg, quadTest,
        Finsupp.linearCombination_single, one_smul]
      change (if i ∈ s ∧ j ∈ s ∧ On s (cut i j a.val) then
        (∑ k, cut i j a.val k) • p else 0) = _
      by_cases hi : i ∈ s
      · by_cases hj : j ∈ s
        · have hsum := congrArg (fun f : V → ℕ ↦ ∑ k, f k) (cut_recover h.1.ne a.val)
          simp only [Pi.add_apply, sum_add_distrib, dot_total] at hsum
          have := a.property.2
          rw [on_cut hi hj, parity_smul hp (b := a.val i + a.val j) (by omega)]
        · simp [hj]
      · simp [hi]
    · rw [read_absent _ (by simpa [min_eq_left h.1.le, max_eq_right h.1.le] using hg)]
      symm
      exact ite_eq_right fun hh ↦ hg (hs i hh.1 j hh.2.1 h.1)
  split
  · rename_i ha
    rw [sum_inside_pair s]
    · refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
      split
      · rename_i h
        simp [he i j h, hi, hj, ha]
      · rfl
    intro i j
    split
    · rename_i h
      rw [he i j h]
      split
      · rename_i h'
        exact fun _ ↦ ⟨h'.1, h'.2.1⟩
      · simp
    · simp
  · rename_i ha
    refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
    split
    · rename_i h
      simp [he i j h, ha]
    · rfl

omit [Fintype V] in
theorem parity_on_four {p : P} (hp : p+p=0) (hn : N%2 = 0)
    {s : Finset V} (hc : #s = 4) (a : V → ℕ) (hw : ∑ i ∈ s, a i = 2*N) :
    (∑ i ∈ s, ∑ j ∈ s, if i < j ∧ N < a i + a j then (a i + a j) • p else 0) = 0 := by
  obtain ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,rfl⟩ := card_eq_four.mp hc
  simp [hij, hik, hil, hjk, hjl, hkl, sum_insert] at hw
  let d (a' b' : V) := if a' < b' ∧ N < a a' + a b' then (a a' + a b') • p else 0
  have hd (x) : d x x = 0 := by simp [d]
  have pair {x y : V} (h : x ≠ y) : d x y + d y x =
      if N < a x + a y then (a x + a y) • p else 0 := by
    rcases lt_or_gt_of_ne h with h' | h'
    · simp [d, h', h'.not_gt]
    · simp [d, h', h'.not_gt, Nat.add_comm (a y) (a x)]
  change (∑ x ∈ ({i,j,k,l} : Finset V), ∑ y ∈ ({i,j,k,l} : Finset V), d x y) = 0
  calc
    _ = (d i j + d j i + (d k l + d l k)) +
        (d i k + d k i + (d j l + d l j)) +
        (d i l + d l i + (d j k + d k j)) := by
        simp [hij, hik, hil, hjk, hjl, hkl, hd, sum_insert]
        abel
    _ = 0 := by
        rw [pair hij, pair hkl, pair hik, pair hjl, pair hil, pair hjk]
        exact quad_parity hp hn (by omega)

/-- Every four-clique and every two-torsion coefficient gives a test
of the actual differential when `m` is even. -/
theorem quadTest_descends {p : P} (hp : p+p=0) (hn : N%2 = 0)
    {s : Finset V} (hc : #s = 4) (hs : Complete G s) :
    Descends (quadTest G N s p) := by
  have he (a : Source V N 1) : quadTest G N s p (first G N 1 (Finsupp.single a 1)) = 0 := by
    rw [quadTest_column hp hs]
    split
    · rename_i ha
      apply parity_on_four hp hn hc
      rw [sum_subset (subset_univ s) (fun x _ hx ↦ ha x hx)]
      have := a.property.2
      omega
    · rfl
  intro c
  refine Finsupp.induction_linear c (by simp) ?_ ?_
  · intro a b ha hb
    rw [map_add, map_add, ha, hb, add_zero]
  · intro a z
    have h' := congrArg (z • ·) (he a)
    rw [← map_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one, smul_zero] at h'
    exact h'

end ChromaticSlice

end
end CommutingLifts
