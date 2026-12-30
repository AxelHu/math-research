module
public import CommutingLifts.CommutingLeavesAllRows
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Independent p-torsion classes in the integral Pascal quotient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

variable {p n m t : ℕ}

/-- Integral division of the *coefficients* before taking the quotient. -/
def divided (p n : ℕ) : Rows :=
  ∑ i ∈ range (n+1), (n.choose i / p) • generator i (n-i)

theorem killed (hp : p.Prime) (k : ℕ) : p • divided p (p^k) = 0 := by
  rw [divided, Finset.smul_sum]
  refine Eq.trans ?_ (generator_ok.relations (p^k))
  refine sum_congr rfl fun i hi => ?_
  by_cases hz : i = 0
  · simp [hz, generator_ok.left]
  by_cases he : i = p^k
  · simp [he, generator_ok.right]
  rw [smul_smul, Nat.mul_div_cancel' (hp.dvd_choose_pow hz he)]

theorem unit_position (hp : p.Prime) {k : ℕ} (hk : k ≠ 0) :
    ∃ t, 0 < t ∧ t < p^k ∧ ¬ p ∣ (p^k).choose t / p := by
  have h := Choose.minFac_sq_ndvd_gcd_choose_of_isPrimePow (hp.isPrimePow.pow hk)
  rw [hp.pow_minFac hk, sq, Finset.dvd_gcd_iff] at h
  push Not at h
  obtain ⟨i,hi,hnd⟩ := h
  rw [mem_Icc] at hi
  have hn := pow_pos hp.pos k
  refine ⟨i, by omega, by omega, ?_⟩
  rw [Nat.dvd_div_iff_mul_dvd (hp.dvd_choose_pow (by omega) (by omega))]
  exact hnd

def coordinate (p n t i j : ℕ) : ZMod p :=
  if i=t ∧ i+j=n then 1 else 0

theorem coordinate_ok (ht : 0 < t) (hu : t < n) (hd : p ∣ n.choose t) :
    Admissible (coordinate p n t) where
  left j := by simp [coordinate, ht.ne]
  right i := by
    unfold coordinate
    rw [ite_eq_right (by omega)]
  relations m := by
    unfold diagonal
    by_cases h : m=n
    · subst m
      rw [sum_eq_single_of_mem t (mem_range.mpr (by omega))]
      · rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ p).mpr hd, zero_mul]
      · intro i _ hi
        simp [coordinate, hi]
    · refine sum_eq_zero fun i hi => ?_
      rw [mem_range] at hi
      simp [coordinate, Nat.add_sub_of_le (show i ≤ m by omega), h]

theorem read_divided (h : Admissible (coordinate p n t)) (ht : t < n) (m : ℕ) :
    extend _ h (divided p m) =
      if m=n then ((n.choose t / p : ℕ) : ZMod p) else 0 := by
  unfold divided
  rw [map_sum]
  simp only [map_nsmul, extend_generator]
  by_cases he : m=n
  · subst m
    rw [ite_eq_left rfl, sum_eq_single_of_mem t (mem_range.mpr (by omega))]
    · simp [coordinate, Nat.add_sub_of_le ht.le, nsmul_eq_mul]
    · intro i _ hi
      simp [coordinate, hi]
  · rw [ite_eq_right he]
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    simp [coordinate, Nat.add_sub_of_le (show i ≤ m by omega), he]

def primeRow (p k : ℕ) : Rows := divided p (p^(k+1))

theorem separate (hp : p.Prime) (k : ℕ) :
    ∃ f : Rows →ₗ[ℤ] ZMod p, (∀ j, j ≠ k → f (primeRow p j) = 0) ∧
      f (primeRow p k) ≠ 0 := by
  obtain ⟨i,hi,hik,hnd⟩ := unit_position hp (Nat.succ_ne_zero k)
  have ha := coordinate_ok hi hik (hp.dvd_choose_pow hi.ne' hik.ne)
  refine ⟨extend _ ha, ?_, ?_⟩
  · intro j hj
    have hn : p^(j+1) ≠ p^(k+1) := fun he =>
      hj (Nat.succ.inj (Nat.pow_right_injective hp.one_lt he))
    rw [primeRow, read_divided ha hik, ite_eq_right hn]
  · rw [primeRow, read_divided ha hik, ite_eq_left rfl]
    exact mt (ZMod.natCast_eq_zero_iff _ p).mp hnd

theorem exact_order (hp : p.Prime) (k : ℕ) :
    addOrderOf (primeRow p k) = p := by
  let := Fact.mk hp
  obtain ⟨f,_,h⟩ := separate hp k
  exact addOrderOf_eq_prime (killed hp (k+1)) fun he => h (by rw [he, map_zero])

end CommutingLeaves

end
end CommutingLifts
