import CriticalNullity.Window
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Repeated harmonic returns, and uniform sparsity in all long intervals. -/

open Finset Filter

namespace CriticalNullity

variable {a : ℕ → ℝ} {K : ℝ}

lemma window_add (a : ℕ → ℝ) (n j k : ℕ) :
    window a n (j + k) = window a n j + window a (n + j) k := by
  simp only [window, sum_range_add, Nat.add_assoc]

lemma window_mono (ha : ∀ i, 0 ≤ a i) {m n k l : ℕ}
    (h : n ≤ m) (hh : m + k ≤ n + l) : window a m k ≤ window a n l := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  have hh' : j + k ≤ l := by omega
  have hn : 0 ≤ window a n j := sum_nonneg fun _ _ => ha _
  apply le_trans (le_add_of_nonneg_left hn)
  rw [← window_add]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hh') fun _ _ _ => ha _

namespace LateBound

/-- Sublinear growth of sums uniformly over all starting indices. -/
theorem sublinear (h : LateBound a K) (ha : ∀ i, 0 ≤ a i) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ m n, window a n m ≤ ε * m + C := by
  obtain ⟨l, hl⟩ := exists_nat_gt (K / ε)
  let L := l + 1
  have hL : K ≤ ε * L := by
    have he' := (div_lt_iff₀ he).mp hl
    rw [mul_comm]
    exact he'.le.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ l)) he.le)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (h L)
  have bound (m n : ℕ) (hn : T ≤ n) : window a n m ≤ ε * m + K := by
    induction m using Nat.strong_induction_on generalizing n with
    | h m ih =>
      by_cases hsmall : m ≤ L
      · exact ((window_mono ha le_rfl (Nat.add_le_add_left hsmall n)).trans
          (hT n hn)).trans (le_add_of_nonneg_left (mul_nonneg he.le (Nat.cast_nonneg m)))
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hsmall)
      have hjm : j < m := by unfold L at hj; omega
      have step := ih j hjm (n + L) (hn.trans (Nat.le_add_right n _))
      rw [hj, window_add, Nat.cast_add]
      exact (add_le_add ((hT n hn).trans hL) step).trans_eq (by ring)
  refine ⟨window a 0 T + K, fun m n => ?_⟩
  by_cases hn : T ≤ n
  · have h0 : 0 ≤ window a 0 T := sum_nonneg fun _ _ => ha _
    exact (bound m n hn).trans (by linarith)
  apply (window_mono ha (Nat.zero_le n) (show n + m ≤ 0 + (T + m) by omega)).trans
  rw [window_add, zero_add]
  exact (add_le_add_right (bound m T le_rfl) _).trans_eq (by ring)

/-- A form of upper Banach density zero for the levels with cost at
least a given positive number. -/
theorem sparse (h : LateBound a K) (ha : ∀ i, 0 ≤ a i) {ε b : ℝ}
    (he : 0 < ε) (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
      (((range m).filter fun i => b ≤ a (n + i)).card : ℝ) ≤ ε * m := by
  obtain ⟨C, hC⟩ := h.sublinear ha (half_pos (mul_pos hb he))
  have hp := half_pos (mul_pos hb he)
  obtain ⟨l, hl⟩ := exists_nat_gt (C / (b * ε / 2))
  filter_upwards [eventually_ge_atTop l] with m hm n
  have hc : C ≤ m * (b * ε / 2) :=
    ((div_lt_iff₀ hp).mp hl).le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hp.le)
  let s := (range m).filter fun i => b ≤ a (n + i)
  have hs : (s.card : ℝ) * b ≤ window a n m := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun i hi => (mem_filter.mp hi).2).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => ha _)
  apply le_of_mul_le_mul_right _ hb
  exact hs.trans ((hC m n).trans (by linarith))

/-- Arbitrarily late returns of arbitrarily long initial portions of
a harmonic profile contradict any finite window bound. -/
theorem harmonic_obstruction (h : LateBound a K) {c : ℝ} (hc : 0 < c)
    (rep : ∀ L : ℕ, ∃ᶠ n : ℕ in atTop, ∀ i < L, c * (↑(i + 1) : ℝ)⁻¹ ≤ a (n + i)) :
    False := by
  obtain ⟨L, hL⟩ := exists_nat_gt (Real.exp (K / c))
  have hb := h.pattern (b := fun i => c * (↑(i + 1) : ℝ)⁻¹) rep L
  rw [← mul_sum] at hb
  have hh : Real.log ↑(L + 1) ≤ K / c := by
    apply (log_add_one_le_harmonic L).trans
    rw [le_div_iff₀ hc, mul_comm, harmonic]
    simpa only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using hb
  have hp : 0 < (↑(L + 1) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  exact (not_lt.mpr ((Real.log_le_iff_le_exp hp).mp hh))
    (hL.trans_le (Nat.cast_le.mpr (Nat.le_succ L)))

end LateBound

end CriticalNullity
