module
public import CommutingLifts.ChromaticSliceParity
public import Mathlib.Data.ZMod.Basic

/-!
# Sharpness on any four-clique and evaluation on its private generators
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

variable {s : Finset V} {i j k l : V}

theorem quad_read_at (s : Finset V) (p : P) (hij : i ≠ j)
    (he : G (min i j) (max i j)) {b : V → ℕ} (hi : b i = 0) (hj : b j = 0)
    (hw : (∑ k, b k) + 1 ≤ N) :
    readPair (quadTest G N s p) i j b =
      if i ∈ s ∧ j ∈ s ∧ On s b then (∑ k, b k) • p else 0 := by
  have hc : cut i j b = b := by
    ext l
    simp only [cut]
    split
    · rename_i h
      rcases h with rfl | rfl <;> simp_all
    · rfl
  have ho : min i j < max i j := by
    rcases lt_or_gt_of_ne hij with h | h
    · simpa [min_eq_left h.le, max_eq_right h.le] using h
    · simpa [min_eq_right h.le, max_eq_left h.le] using h
  rw [readPair, edgeVector, dite_eq_left (And.intro ho (And.intro he (by rwa [hc]))),
    quadTest, Finsupp.linearCombination_single, one_smul]
  change (if min i j ∈ s ∧ max i j ∈ s ∧ On s (cut i j b)
    then (∑ k, cut i j b k) • p else 0) = _
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h, hc]
  · simp only [min_eq_right h, max_eq_left h, hc, and_left_comm]

omit [Fintype V] in
theorem Complete.pair (hs : Complete G s) (hi : i ∈ s) (hj : j ∈ s) (h : i ≠ j) :
    G (min i j) (max i j) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    exact hs i hi j hj h
  · rw [min_eq_right h.le, max_eq_left h.le]
    exact hs j hj i hi h

/-- Even at `m=4`, use exterior deficits `1,0` to detect the clique. -/
theorem quadTest_nonzero (hN : 2 ≤ N) (hc : #s = 4) (hs : Complete G s) {p : P}
    (hp : p ≠ 0) : quadTest G N s p ≠ 0 := by
  obtain ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,rfl⟩ := card_eq_four.mp hc
  have he := hs.pair (i := i) (j := j) (by simp) (by simp) hij
  have hq := quad_read_at (N := N) {i,j,k,l} p hij he (b := dot k 1)
    (dot_ne hik 1) (dot_ne hjk 1) (by simpa using hN)
  have h_on : On {i,j,k,l} (dot k 1) := by
    intro t ht
    exact dot_ne (by intro h; subst t; simp at ht) _
  simp [h_on] at hq
  intro hz
  rw [hz, readPair, LinearMap.zero_apply] at hq
  exact hp hq.symm

/-- A four-clique obstructs surjectivity for every even `m ≥ 4`. -/
theorem sharp (hN : 2 ≤ N) (hn : N%2 = 0) (hc : #s = 4) (hs : Complete G s) :
    ¬ Function.Surjective (first G N 1) := by
  have hp : (1 : ZMod 2) + 1 = 0 := by decide
  exact (quadTest_descends hp hn hc hs).not_surjective (quadTest_nonzero hN hc hs one_ne_zero)

omit [Fintype V] in
theorem on_two {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    On s (dot k a + dot l b) ↔ k ∈ s ∧ l ∈ s := by
  constructor
  · intro h
    constructor
    · by_contra hk
      have h' := h k hk
      rw [Pi.add_apply, dot_same] at h'
      omega
    · by_contra hl
      have h' := h l hl
      rw [Pi.add_apply, dot_same] at h'
      omega
  · rintro ⟨hk, hl⟩ t ht
    have htk : t ≠ k := fun h ↦ ht (h.symm ▸ hk)
    have htl : t ≠ l := fun h ↦ ht (h.symm ▸ hl)
    simp [dot_ne htk, dot_ne htl]

/-- A probe on a full four-set can see no other four-set. -/
theorem quad_probe (hs : #s = 4) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (he : G (min i j) (max i j))
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hw : a+b+1 ≤ N) (p : P) :
    readPair (quadTest G N s p) i j (dot k a + dot l b) =
      if ({i,j,k,l} : Finset V) = s then (a+b) • p else 0 := by
  have h4 : #({i,j,k,l} : Finset V) = 4 :=
    card_eq_four.mpr ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,rfl⟩
  have heq : i ∈ s ∧ j ∈ s ∧ k ∈ s ∧ l ∈ s ↔ ({i,j,k,l} : Finset V) = s := by
    constructor
    · rintro ⟨hi,hj,hk,hl⟩
      apply eq_of_subset_of_card_le _ (by omega)
      intro z hz
      simp at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    · rintro rfl; simp
  rw [quad_read_at s p hij he (by simp [dot_ne hik, dot_ne hil])
    (by simp [dot_ne hjk, dot_ne hjl]) (by simpa [sum_add_distrib] using hw)]
  simp only [on_two ha hb, Pi.add_apply, sum_add_distrib, dot_total, heq]

end ChromaticSlice

end
end CommutingLifts
