import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Data.Real.Basic

/-! Recovery of the finite gap multiset from its first m power sums. -/

noncomputable section

namespace AtomPerturbations

open MvPolynomial

variable {m : ℕ}

/-- The unordered list of gaps, retaining zeros and multiplicities. -/
def gaps (u : Fin m → ℝ) : Multiset ℝ := Finset.univ.val.map u

/-- The power sum p_n of a gap list. -/
def gapMoment (u : Fin m → ℝ) (n : ℕ) : ℝ := ∑ i, u i ^ n

private theorem newton_step (u : Fin m → ℝ) (k : ℕ) :
    (k : ℝ) * (gaps u).esymm k = (-1 : ℝ) ^ (k + 1) *
      ∑ a ∈ Finset.antidiagonal k with a.1 < k,
        (-1 : ℝ) ^ a.1 * (gaps u).esymm a.1 * gapMoment u a.2 := by
  have h := congrArg (aeval u) (mul_esymm_eq_sum (Fin m) ℝ k)
  simpa only [map_mul, map_natCast, aeval_esymm_eq_multiset_esymm, map_pow, map_neg,
    map_one, map_sum, psum, aeval_X, gaps, gapMoment] using h

/-- Truncated power sums already recover elementary symmetric coefficients
through the same order. -/
theorem esymm_of_gapMoments {u v : Fin m → ℝ} {N : ℕ}
    (h : ∀ n, 1 ≤ n → n ≤ N → gapMoment u n = gapMoment v n)
    {k : ℕ} (hk : k ≤ N) : (gaps u).esymm k = (gaps v).esymm k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk0 : k = 0
    · subst k
      simp [Multiset.esymm]
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk0 : (k : ℝ) ≠ 0)
    rw [newton_step, newton_step]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨ha, hlt⟩ := Finset.mem_filter.mp ha
    have he := Finset.mem_antidiagonal.mp ha
    rw [ih a.1 hlt (by omega), h a.2 (by omega) (by omega)]

/-- The first m gap moments identify the m-element multiset, including
repeated values. The entries need not be positive or distinct. -/
theorem gaps_of_moments {u v : Fin m → ℝ}
    (h : ∀ n, 1 ≤ n → n ≤ m → gapMoment u n = gapMoment v n) :
    gaps u = gaps v := by
  have hprod : ((gaps u).map fun t => Polynomial.X - Polynomial.C t).prod =
      ((gaps v).map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm]
    have hcard (x : Fin m → ℝ) : (gaps x).card = m := by simp [gaps]
    rw [hcard, hcard]
    apply Finset.sum_congr rfl
    intro k hk
    rw [esymm_of_gapMoments h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  simpa only [Polynomial.roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots hprod

theorem gapMoment_congr {u v : Fin m → ℝ} (h : gaps u = gaps v) (n : ℕ) :
    gapMoment u n = gapMoment v n := by
  have hc := congrArg (fun s : Multiset ℝ => (s.map fun t => t ^ n).sum) h
  simpa only [gaps, Multiset.map_map, Function.comp_def] using hc

end AtomPerturbations
