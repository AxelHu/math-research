module
public import CommutingLifts.ThreeLaneLeading

/-!
# The full-root condition from the top coefficient of a monic recurrence
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ThreeLane

open Finset
open scoped Classical

open Polynomial Finset

namespace Step

variable {R S : Type*} [CommRing R] [CommRing S]
variable {f : R →+* S} {x : S} {k : ℕ} {K W D : R[X]}

theorem kill_coeff (hw : W.natDegree ≤ k) (hx : eval x (W.map f) = 0) :
    reduce f x k (W.coeff k) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  refine ⟨fun i => -W.coeff i, ?_⟩
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_map_le.trans hw)), sum_range_succ] at hx
  simp only [coeff_map] at hx
  simp only [map_neg, neg_mul, sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hx)

theorem index_lt (h : lead f x k ≠ ⊤) (hm : K.Monic)
    (hx : eval x (K.map f) = 0) : k < K.natDegree := by
  by_contra! hk
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h' : (K * X^a).natDegree ≤ K.natDegree + a :=
    natDegree_mul_le.trans (Nat.add_le_add_left (natDegree_X_pow_le a) _)
  have kill := kill_coeff h' (f := f) (x := x) (by simp [hx])
  rw [coeff_mul_X_pow, hm.coeff_natDegree] at kill
  exact h ((Ideal.eq_top_iff_one _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp kill))

theorem shift_degree (hm : K.Monic) (hs : K.natDegree = k+1) (hw : W.natDegree ≤ k) :
    (X * W - C (W.coeff k) * K).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  rintro (_ | i) hi
  · omega
  rw [coeff_sub, coeff_X_mul, coeff_C_mul]
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | hi'
  · rw [← he, ← hs, hm.coeff_natDegree, mul_one, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (hw.trans_lt hi'),
      coeff_eq_zero_of_natDegree_lt (show K.natDegree < i+1 by omega), mul_zero, sub_zero]

theorem kill_down (hm : K.Monic) (hs : K.natDegree = k+1)
    (hx : eval x (K.map f) = 0) (n i : ℕ) (hi : i + n = k)
    (hw : W.natDegree ≤ k) (hy : eval x (W.map f) = 0) :
    reduce f x k (W.coeff i) = 0 := by
  induction n generalizing i W with
  | zero =>
    rw [show i = k by omega]
    exact kill_coeff hw hy
  | succ n ih =>
    have hh := ih (i+1) (by omega) (shift_degree hm hs hw) (by simp [hy, hx])
    rw [coeff_sub, coeff_X_mul, coeff_C_mul, map_sub, _root_.map_mul, kill_coeff hw hy,
      zero_mul, sub_zero] at hh
    exact hh

/-- No assumption that x is a simple root, even in residue fields. -/
theorem full (hm : K.Monic) (hs : K.natDegree = k+1)
    (hx : eval x (K.map f) = 0) (hy : eval x (D.map f) = 0) :
    K.map (reduce f x k) ∣ D.map (reduce f x k) := by
  have hne : K ≠ 1 := by
    intro he
    rw [he, natDegree_one] at hs
    omega
  have hw := natDegree_modByMonic_lt D hm hne
  rw [hs] at hw
  have hz : eval x ((D %ₘ K).map f) = 0 := by
    simp [modByMonic_eq_sub_mul_div, hy, hx]
  rw [← modByMonic_eq_zero_iff_dvd (hm.map _), ← map_modByMonic _ hm]
  ext i
  rw [coeff_map, coeff_zero]
  by_cases hi : i ≤ k
  · exact kill_down hm hs hx (k-i) i (by omega) (Nat.le_of_lt_succ hw) hz
  rw [coeff_eq_zero_of_natDegree_lt (show (D %ₘ K).natDegree < i by omega), map_zero]

end Step

end ThreeLane

end
end CommutingLifts
