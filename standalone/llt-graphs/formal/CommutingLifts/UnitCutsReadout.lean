module
public import CommutingLifts.UnitCutsInitial

/-!
# Recover the Jordan multiplicities from the pad tests
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace UnitCuts

open Finset
open scoped Classical

namespace Readout

/-- The indices of both states and tests are 1,...,r. We use zero solely
for the starting value when taking a finite difference. -/
def entry (r a c : ℕ) : ℤ := (a : ℤ) * c - ↑(a+c-r)

def tests (r : ℕ) (v : ℕ → ℤ) (c : ℕ) : ℤ :=
  ∑ a ∈ Icc 1 r, v a * entry r a c

lemma start (r : ℕ) (v : ℕ → ℤ) : tests r v 0 = 0 := by
  apply sum_eq_zero
  intro i hi
  rw [mem_Icc] at hi
  simp [entry, Nat.sub_eq_zero_of_le hi.2]

lemma second (r a c : ℕ) :
    entry r a (c+1) - entry r a c - (entry r a (c+2) - entry r a (c+1)) =
    if a+c+1 = r then 1 else 0 := by
  unfold entry
  push_cast
  have m : (a : ℤ)*(c+1 : ℤ) = a*c + (a : ℤ) := by ring
  have n : (a : ℤ)*(c+2 : ℤ) = a*c + 2*(a : ℤ) := by ring
  rw [m, n]
  split <;> omega

theorem short (r : ℕ) (v : ℕ → ℤ) (a : ℕ) (lo : 1 ≤ a) (hi : a < r) :
    tests r v (r-a) - tests r v (r-a-1) -
      (tests r v (r-a+1) - tests r v (r-a)) = v a := by
  let c := r-a-1
  change tests r v (r-a) - tests r v c - (tests r v (r-a+1) - tests r v (r-a)) = _
  rw [show r-a = c+1 by unfold c; omega, show c+1+1 = c+2 by omega]
  unfold tests
  simp only [← sum_sub_distrib, ← mul_sub, second]
  rw [sum_eq_single_of_mem a (mem_Icc.mpr ⟨lo,hi.le⟩)]
  · simp [show a+c+1 = r by unfold c; omega]
  · intro i _ ne
    simp [show i+c+1 ≠ r by unfold c; omega]

theorem separate {r : ℕ} (hr : 2 ≤ r) {v w : ℕ → ℤ}
    (h : ∀ c, 1 ≤ c → c ≤ r → tests r v c = tests r w c) :
    ∀ a, 1 ≤ a → a ≤ r → v a = w a := by
  have e (c : ℕ) (hc : c ≤ r) : tests r v c = tests r w c := by
    by_cases z : c = 0
    · rw [z,start,start]
    · exact h c (by omega) hc
  have s (a : ℕ) (l : 1 ≤ a) (u : a < r) : v a = w a := by
    rw [← short r v a l u, ← short r w a l u, e (r-a) (by omega),
      e (r-a-1) (by omega), e (r-a+1) (by omega)]
  intro a lo hi
  by_cases t : a < r
  · exact s a lo t
  have m : tests r v 1 - tests r w 1 = 0 := sub_eq_zero.mpr (e 1 (by omega))
  unfold tests at m
  rw [← sum_sub_distrib, sum_eq_single_of_mem a (mem_Icc.mpr ⟨lo,hi⟩)] at m
  · rw [← sub_mul] at m
    have ne : entry r a 1 ≠ 0 := by unfold entry; rw [Nat.cast_one, mul_one]; omega
    exact sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_right ne)
  · intro i hmem ine
    rw [mem_Icc] at hmem
    rw [s i hmem.1 (by omega), sub_self]

end Readout

end UnitCuts

end
end CommutingLifts
