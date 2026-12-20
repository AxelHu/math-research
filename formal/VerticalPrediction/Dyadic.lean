import VerticalPrediction.Gram
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Dyadic phases under cubing

An odd dyadic phase of denominator at least 16 has an antiperiod
which is half its period. The argument needs no Gauss sum estimates.
-/

namespace VerticalPrediction

open Function
noncomputable section

def phase (z : ℂ) (j : ℕ) := z ^ (3 ^ j)

lemma phase_add (z : ℂ) (i j : ℕ) : phase z (i+j) = phase (phase z i) j := by
  simp only [phase, pow_add, pow_mul]

lemma phase_pow (z : ℂ) (m j : ℕ) : phase (z ^ m) j = phase z j ^ m := by
  simp only [phase, ← pow_mul, Nat.mul_comm m]

lemma phase_root {z : ℂ} {m : ℕ} (h : z ^ m = -1) (j : ℕ) :
    phase z j ^ m = -1 := by
  rw [← phase_pow, h, phase]
  exact ((show Odd (3:ℕ) from ⟨1,rfl⟩).pow).neg_one_pow

lemma three_pow (k : ℕ) : ∃ u : ℕ, Odd u ∧ 3 ^ (2 ^ (k + 1)) = 1 + 2 ^ (k + 3) * u := by
  induction k with
  | zero => exact ⟨1, ⟨0,rfl⟩, rfl⟩
  | succ k ih =>
    obtain ⟨u, hu, he⟩ := ih
    refine ⟨u * (2 * (2 ^ (k+1) * u) + 1), hu.mul ⟨_,rfl⟩, ?_⟩
    rw [pow_succ 2 (k+1), pow_mul, he]
    ring

lemma phase_anti {z : ℂ} {k : ℕ} (hz : z ^ (2 ^ (k+3)) = -1) (j : ℕ) :
    phase z (2 ^ (k+1) + j) = -phase z j := by
  have h : phase z (2 ^ (k+1)) = -z := by
    obtain ⟨u, hu, he⟩ := three_pow k
    rw [phase, he, pow_add, pow_mul, hz, hu.neg_one_pow]
    ring
  rw [phase_add, h, phase, phase, (show Odd (3:ℕ) from ⟨1,rfl⟩).pow.neg_pow]

lemma phase_period {z : ℂ} {k : ℕ} (hz : z ^ (2 ^ (k+3)) = -1) (j : ℕ) :
    phase z (2 ^ (k+2) + j) = phase z j := by
  rw [pow_succ 2 (k+1), Nat.mul_two, Nat.add_assoc, phase_anti hz,
    phase_anti hz, neg_neg]

lemma phase_iterate (z : ℂ) (j : ℕ) : (fun w : ℂ => w^3)^[j] z = phase z j := by
  induction j with
  | zero => simp [phase]
  | succ j ih =>
    rw [iterate_succ_apply', ih, phase, phase, pow_succ 3 j, pow_mul]

lemma phase_collision {z : ℂ} {k r u : ℕ} (hz : z ^ (2 ^ (k+3)) = -1)
    (he : phase z r = phase z u) : r % (2 ^ (k+2)) = u % (2 ^ (k+2)) := by
  let f (w : ℂ) := w^3
  have hp : IsPeriodicPt f (2 ^ (k+2)) z := by
    change f^[2 ^ (k+2)] z = z
    rw [phase_iterate]
    simpa [phase] using phase_period hz 0
  have hm : minimalPeriod f z = 2 ^ (k+2) := by
    obtain ⟨j,hj,heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hp.minimalPeriod_dvd
    by_cases h : j = k + 2
    · rw [heq, h]
    have hj' : j ≤ k+1 := by omega
    have hbad : IsPeriodicPt f (2 ^ (k+1)) z :=
      isPeriodicPt_iff_minimalPeriod_dvd.mpr (heq ▸ pow_dvd_pow 2 hj')
    change f^[2 ^ (k+1)] z = z at hbad
    rw [phase_iterate] at hbad
    have hn : z ≠ 0 := by
      intro h0
      simp [h0] at hz
    have hneg : phase z (2^(k+1)) = -z := by
      simpa [phase] using phase_anti hz 0
    exact False.elim (hn (by linear_combination (hneg - hbad) / 2))
  have hd : 0 < 2 ^ (k+2) := by positivity
  have hi := iterate_eq_iterate_iff_of_lt_minimalPeriod (f := f) (x := z)
    (show r % (2^(k+2)) < minimalPeriod f z by rw [hm]; exact Nat.mod_lt _ hd)
    (show u % (2^(k+2)) < minimalPeriod f z by rw [hm]; exact Nat.mod_lt _ hd)
  apply hi.mp
  rw [hp.iterate_mod_apply, hp.iterate_mod_apply, phase_iterate, phase_iterate, he]

lemma anti_sum {a : ℕ → ℂ} {p : ℕ} (h : ∀ j, a (p+j) = -a j)
    {n : ℕ} (hn : p * 2 ∣ n) :
    ∑ j ∈ Finset.range n, a j = 0 := by
  obtain ⟨m,rfl⟩ := hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add, Nat.mul_two p,
      Finset.sum_range_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [show (p+p)*m + (p+j) = p+((p+p)*m+j) by omega, h, add_neg_cancel]

lemma dyadic_sum {z : ℂ} {k J : ℕ} (hz : z ^ (2 ^ (k+3)) = -1)
    (hJ : 2 ^ (k+2) ∣ J) : ∑ j ∈ Finset.range J, phase z j = 0 :=
  anti_sum (phase_anti hz) (by rwa [← pow_succ])

lemma dyadic_sum_or_small {z : ℂ} {k J : ℕ} (hz : z ^ (2 ^ k) = 1)
    (hJ : 2 ^ k ∣ J) (h8 : z ^ 8 ≠ 1) :
    ∑ j ∈ Finset.range J, phase z j = 0 := by
  induction k with
  | zero =>
    have h : z = 1 := by simpa using hz
    simp [h] at h8
  | succ k ih =>
    have hd : 2 ^ k ∣ J := dvd_trans (pow_dvd_pow 2 (Nat.le_succ k)) hJ
    rw [pow_succ, pow_mul, sq_eq_one_iff] at hz
    rcases hz with h|h
    · exact ih h hd
    by_cases hk : 3 ≤ k
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact dyadic_sum h (dvd_trans (pow_dvd_pow 2 (by omega)) hd)
    · have hh : z ^ 8 = 1 := by
        obtain ⟨d,he⟩ := pow_dvd_pow 2 (show k+1 ≤ 3 by omega)
        rw [show (8:ℕ) = 2 ^ (k+1) * d from he, pow_mul, pow_succ 2 k, pow_mul, h]
        norm_num
      exact False.elim (h8 hh)

end
end VerticalPrediction
