import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

/-!
# The universal denominator

A contribution of degrees j₁,...,jₛ in the product of s logarithms
comes with one further denominator s! from the exponential.
-/

namespace PrimeObstruction

def multiplier (c : ℕ) : ℕ := (Icc 1 c).lcm id

theorem multiplier_ne_zero (c : ℕ) : multiplier c ≠ 0 := by
  apply lcm_ne_zero_iff.mpr
  intro i hi
  exact Nat.ne_of_gt (mem_Icc.mp hi).1

theorem dvd_multiplier {c i : ℕ} (hi : 1 ≤ i) (hic : i ≤ c) :
    i ∣ multiplier c :=
  dvd_lcm (f := id) (mem_Icc.mpr ⟨hi, hic⟩)

theorem multiplier_dvd {c k : ℕ} (h : ∀ i, 1 ≤ i → i ≤ c → i ∣ k) :
    multiplier c ∣ k :=
  lcm_dvd_iff.mpr fun i hi => h i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2

private theorem pay_factorial {p s t : ℕ} (hp : p.Prime) (ht : t < p) (hs : t ≤ s) :
    (s.factorial).factorization p + t ≤ s := by
  rw [Nat.factorization_def _ hp]
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hz : padicValNat p s.factorial = 0
  · omega
  have hpos : 0 < s := by
    have := padicValNat_factorial_le p s
    omega
  have hbound := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hpos.ne'
  have htwo := hp.two_le
  have hmul := Nat.mul_le_mul_left (p - 2) (show 1 ≤ padicValNat p s.factorial by omega)
  rw [show p - 1 = p - 2 + 1 by omega, Nat.add_mul, one_mul] at hbound
  rw [Nat.mul_one] at hmul
  omega

variable {ι : Type*} {s : Finset ι} {j : ι → ℕ} {c : ℕ}

private theorem few_large {p : ℕ} (hp : p.Prime)
    (hpos : ∀ i ∈ s, 0 < j i) (htot : ∑ i ∈ s, j i ≤ c) :
    #{i ∈ s | Nat.log p c ≤ (j i).factorization p} < p := by
  let t := s.filter fun i => Nat.log p c ≤ (j i).factorization p
  have ht : t ⊆ s := filter_subset _ _
  apply Nat.lt_of_mul_lt_mul_right (a := p ^ Nat.log p c)
  calc
    t.card * p ^ Nat.log p c = ∑ _i ∈ t, p ^ Nat.log p c := by simp
    _ ≤ ∑ i ∈ t, j i := by
      apply Finset.sum_le_sum
      intro i hi
      have h := hpos i (ht hi)
      exact Nat.le_of_dvd h ((hp.pow_dvd_iff_le_factorization h.ne').mpr
        (mem_filter.mp hi).2)
    _ ≤ ∑ i ∈ s, j i := sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => Nat.zero_le _)
    _ ≤ c := htot
    _ < p * p ^ Nat.log p c := by
      rw [Nat.mul_comm, ← pow_succ]
      exact Nat.lt_pow_succ_log_self hp.one_lt _

/-- Integrated coefficient bound for every ordered list of logarithm degrees. -/
theorem denominator_dvd (hc : 0 < c) (hpos : ∀ i ∈ s, 0 < j i)
    (htot : ∑ i ∈ s, j i ≤ c) :
    s.card.factorial * (∏ i ∈ s, j i) ∣ (multiplier c) ^ s.card := by
  have hn : ∀ i ∈ s, j i ≠ 0 := fun i hi => (hpos i hi).ne'
  have hm := multiplier_ne_zero c
  have hprod := prod_ne_zero_iff.mpr hn
  apply (Nat.factorization_prime_le_iff_dvd
    (mul_ne_zero (Nat.factorial_ne_zero s.card) hprod)
    (pow_ne_zero s.card hm)).mp
  intro p hp
  rw [Nat.factorization_mul (Nat.factorial_ne_zero s.card) hprod,
    Finsupp.add_apply, Nat.factorization_prod_apply hn,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hmexp : Nat.log p c ≤ (multiplier c).factorization p :=
    (hp.pow_dvd_iff_le_factorization hm).mp
      (dvd_multiplier (Nat.pow_pos hp.pos) (Nat.pow_log_le_self p hc.ne'))
  let P := fun i => Nat.log p c ≤ (j i).factorization p
  have hpay := pay_factorial hp (few_large hp hpos htot) (card_filter_le s P)
  have hcard : (s.filter P).card + (s.filter fun i => ¬ P i).card = s.card := by
    simpa only [sum_const, smul_eq_mul, mul_one] using
      sum_filter_add_sum_filter_not s P (fun _ => 1 : ι → ℕ)
  have hsmall : (s.filter fun i => ¬ P i).card + ∑ i ∈ s, (j i).factorization p ≤
      s.card * (multiplier c).factorization p := by
    rw [card_filter, ← sum_add_distrib]
    calc
      _ ≤ ∑ _i ∈ s, (multiplier c).factorization p := by
        apply sum_le_sum
        intro i hi
        split
        · unfold P at *
          omega
        · have hci : j i ≤ c :=
            (single_le_sum (f := j) (fun _ _ => Nat.zero_le _) hi).trans htot
          have hle := (Nat.factorization_le_iff_dvd (hn i hi) hm).mpr
            (dvd_multiplier (hpos i hi) hci) p
          omega
      _ = _ := by simp
  change (s.card.factorial).factorization p + (s.filter P).card ≤ s.card at hpay
  omega

end PrimeObstruction
