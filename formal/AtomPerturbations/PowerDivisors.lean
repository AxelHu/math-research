import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
For the scalar equation of the two-atom boundary we use index m = n + 2.
The integrated recurrence has a denominator j on the lag j - 1.  In
each p-block it is the lag p - 1, not the largest lag, that propagates
the exact denominator to the next multiple of an odd prime p.
-/

namespace AtomPerturbations.Power
open Finset

variable {p m j : ℕ} [hp : Fact p.Prime]

/-- Multiplier of the predecessor at index m + 1 - j. -/
def weight (m j : ℕ) : ℚ :=
  ((m - 1 - j).choose (j - 1) : ℚ) / j

omit hp in
private theorem prime_power_bound (hp3 : 3 ≤ p) {d : ℕ} (hd : 2 ≤ d) :
    (d + 1) * p ≤ p ^ d := by
  induction d, hd using Nat.le_induction with
  | base => rw [pow_two]; exact Nat.mul_le_mul_right p hp3
  | succ d hd ih =>
    rw [pow_succ]
    calc
      (d + 1 + 1) * p ≤ ((d + 1) * p) * p := by
        apply Nat.mul_le_mul_right
        have := Nat.mul_le_mul_left (d + 1) hp3
        omega
      _ ≤ p ^ d * p := Nat.mul_le_mul_right _ ih

/-- A denominator below the next power costs at most d p-adic digits. -/
private theorem val_lt {d : ℕ} (hj : 0 < j) (h : j < p ^ d) :
    padicValNat p j < d := by
  have hle := Nat.le_of_dvd hj (pow_padicValNat_dvd (p := p))
  exact lt_of_not_ge fun hge =>
    h.not_ge ((Nat.pow_le_pow_right hp.out.pos hge).trans hle)

omit hp in
private theorem val_zero {n : ℕ} (h : ¬ p ∣ n) : padicValNat p n = 0 := by
  by_contra hne
  exact h (dvd_trans (dvd_pow_self p hne) pow_padicValNat_dvd)

omit hp in
private theorem below_twice (hj : 0 < j) (h : j < 2 * p)
    (hne : j ≠ p) : ¬ p ∣ j := by
  rintro ⟨k, rfl⟩
  rcases lt_or_ge k 2 with hk | hk
  · rcases (by omega : k = 0 ∨ k = 1) with h0 | h1
    · simp [h0] at hj
    · simp [h1] at hne
  · exact h.not_ge (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left p hk)

theorem denominator_norm (x : ℚ) (hj : 0 < j) :
    padicNorm p (x / j) = padicNorm p x * (p : ℚ) ^ padicValNat p j := by
  rw [padicNorm.div, padicNorm.eq_zpow_of_nonzero (Nat.cast_ne_zero.mpr hj.ne'),
    padicValRat.of_nat, zpow_neg, zpow_natCast, div_inv_eq_mul]

theorem denominator_block (hp3 : 3 ≤ p) (hm : 0 < m) :
    padicValNat p m ≤ m / p ∧
    (p ≤ m → m ≠ p → padicValNat p m < m / p) := by
  have up := Nat.lt_mul_div_succ m hp.out.pos
  rw [Nat.mul_comm p] at up
  by_cases hs : m < p
  · rw [val_zero (Nat.not_dvd_of_pos_of_lt hm hs)]
    exact ⟨Nat.zero_le _, fun h => (hs.not_ge h).elim⟩
  by_cases he : m = p
  · subst m
    simp [hp.out.pos]
  have hd : 1 ≤ m / p := (Nat.le_div_iff_mul_le hp.out.pos).mpr (by simpa using le_of_not_gt hs)
  suffices hl : padicValNat p m < m / p from ⟨hl.le, fun _ _ => hl⟩
  rcases hd.eq_or_lt with hk | hk
  · rw [← hk] at up ⊢
    rw [val_zero (below_twice hm up he)]
    decide
  exact val_lt hm (up.trans_le (prime_power_bound hp3 hk))

private theorem choose_last_digit (hp3 : 3 ≤ p) {n : ℕ} :
    ¬ p ∣ n.choose (p - 1) ↔ p ∣ n + 1 := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := n) (k := p - 1) (p := p)
  have ht : p - 1 < p := by omega
  rw [Nat.mod_eq_of_lt ht, Nat.div_eq_of_lt ht, Nat.choose_zero_right, mul_one] at h
  rw [h.dvd_iff (dvd_refl p), Nat.dvd_iff_mod_eq_zero (m := p) (n := n + 1)]
  have hn := Nat.mod_lt n hp.out.pos
  rw [← Nat.mod_add_mod n p 1]
  by_cases he : n % p = p - 1
  · rw [he, Nat.choose_self, Nat.sub_add_cancel hp.out.pos, Nat.mod_self]
    simp [hp.out.ne_one]
  rw [Nat.choose_eq_zero_of_lt (by omega : n % p < p - 1),
    Nat.mod_eq_of_lt (by omega : n % p + 1 < p)]
  simp

private theorem special_weight (hp3 : 3 ≤ p) (hpm : p < m) :
    (p ∣ m → padicNorm p (weight m p) = p) ∧
    (¬ p ∣ m → padicNorm p (weight m p) ≤ 1) := by
  have h : ¬p ∣ (m - 1 - p).choose (p - 1) ↔ p ∣ m := by
    have a : m - 1 - p + 1 + p = m := by omega
    exact (choose_last_digit hp3).trans
      ((Nat.dvd_add_iff_left (m := m - 1 - p + 1) (dvd_refl p)).trans (by rw [a]))
  unfold weight
  constructor
  · intro hd
    rw [padicNorm.div, (padicNorm.nat_eq_one_iff _).mpr (h.mpr hd),
      padicNorm.padicNorm_p hp.out.one_lt, one_div, inv_inv]
  · intro hd
    obtain ⟨v, hv⟩ := not_not.mp (mt h.mp hd)
    have hne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.pos.ne'
    rw [hv, Nat.cast_mul, mul_div_cancel_left₀ _ hne]
    exact padicNorm.of_nat v

/-- Number of block boundaries crossed by a lag of j - 1. -/
def crossed (p m j : ℕ) := m / p - (m + 1 - j) / p

omit hp in
theorem crossed_add (hj : 2 ≤ j) :
    crossed p m j + (m + 1 - j) / p = m / p :=
  Nat.sub_add_cancel (Nat.div_le_div_right (by omega))

omit hp in
private theorem lag_size (hj : 2 ≤ j) (hm : j < m) :
    j ≤ p * crossed p m j + m % p + 1 := by
  have hx := congrArg (p * ·) (crossed_add (p := p) (m := m) hj)
  dsimp only at hx
  rw [Nat.mul_add] at hx
  have hprev := Nat.mul_div_le (m + 1 - j) p
  have hmod := Nat.div_add_mod m p
  omega

private theorem ordinary_lag (hp3 : 3 ≤ p) (hj : 2 ≤ j) (hne : j ≠ p)
    {d : ℕ} (h : j ≤ p * d + p) :
    padicValNat p j ≤ d ∧
    (j < p * d + p → 0 < d → padicValNat p j < d) := by
  have hj0 : 0 < j := by omega
  rcases d with _ | d
  · simp only [Nat.mul_zero, zero_add] at h
    rw [val_zero (Nat.not_dvd_of_pos_of_lt hj0 (lt_of_le_of_ne h hne))]
    omega
  constructor
  · have hh : j < p ^ (d + 1 + 1) := by
      apply lt_of_lt_of_le _ (prime_power_bound hp3 (Nat.le_add_left 2 d))
      rw [Nat.mul_comm p] at h
      rw [Nat.add_mul, one_mul] at h ⊢
      nlinarith
    exact Nat.le_of_lt_succ (val_lt hj0 hh)
  · intro hl _
    cases d with
    | zero =>
      rw [val_zero (below_twice hj0 (by simpa [two_mul] using hl) hne)]
      exact Nat.zero_lt_one
    | succ d =>
      apply val_lt hj0
      exact lt_of_lt_of_le hl (by
        rw [← Nat.mul_succ, Nat.mul_comm]
        exact prime_power_bound hp3 (by omega))

/-- For m divisible by p the predecessor at lag p - 1 is in the
previous block with residue one. -/
theorem lag_prime (hp3 : 3 ≤ p) (hpm : p < m) (hm : m % p = 0) :
    crossed p m p = 1 ∧ (m + 1 - p) % p = 1 ∧
    padicNorm p (weight m p) = p := by
  have ht : m + 1 - p + p = m + 1 := by omega
  have hr : (m + 1) % p = 1 := by
    rw [Nat.add_mod, hm, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hq := congrArg (· / p) ht
  dsimp only at hq
  rw [Nat.add_div_right _ hp.out.pos, Nat.succ_div (a := m),
    if_neg (by rw [Nat.dvd_iff_mod_eq_zero]; omega)] at hq
  have hr' := congrArg (· % p) ht
  dsimp only at hr'
  rw [Nat.add_mod_right, hr] at hr'
  exact ⟨by unfold crossed; omega, hr', (special_weight hp3 hpm).1
    (Nat.dvd_of_mod_eq_zero hm)⟩

/-- With residue one the preceding term has residue zero, and its
lag-one weight is a unit. -/
theorem lag_two (hp3 : 3 ≤ p) (hpm : p ≤ m) (hm : m % p = 1) :
    crossed p m 2 = 0 ∧ (m + 1 - 2) % p = 0 ∧
    padicNorm p (weight m 2) = 1 := by
  have hq := Nat.mod_add_div m p
  have ht : m + 1 - 2 = p * (m / p) := by omega
  have hd : p ∣ m + 1 - 2 := by rw [ht]; exact dvd_mul_right _ _
  have h2 : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hp3
  have h3 : ¬p ∣ m - 1 - 2 := by
    intro hd'
    have := Nat.dvd_sub hd hd'
    exact h2 (by rwa [show m + 1 - 2 - (m - 1 - 2) = 2 by omega] at this)
  refine ⟨by unfold crossed; rw [ht, Nat.mul_div_cancel_left _ hp.out.pos, Nat.sub_self],
    Nat.dvd_iff_mod_eq_zero.mp hd, ?_⟩
  unfold weight
  rw [show 2 - 1 = (1 : ℕ) by decide, Nat.choose_one_right, padicNorm.div,
    (padicNorm.nat_eq_one_iff _).mpr h3, (padicNorm.nat_eq_one_iff _).mpr h2, div_one]


/-- On the first two residues there is at most one maximal summand.
On the first multiple m = p the indicated lag is outside the sum. -/
def pivot (p m : ℕ) := if m % p = 0 then p else 2

theorem weight_norm (hp3 : 3 ≤ p) (hj : 2 ≤ j) (hm : j < m) :
    padicNorm p (weight m j) ≤ (p : ℚ) ^ crossed p m j ∧
    (m % p ≤ 1 → j ≠ pivot p m →
      padicNorm p (weight m j) < (p : ℚ) ^ crossed p m j) := by
  have hr := Nat.mod_lt m hp.out.pos
  have hl := lag_size (p := p) hj hm
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  by_cases he : j = p
  · subst j
    by_cases hz : p ∣ m
    · have h0 := Nat.dvd_iff_mod_eq_zero.mp hz
      obtain ⟨hd, _, hn⟩ := lag_prime hp3 hm h0
      rw [hd, hn, pow_one]
      exact ⟨le_rfl, fun _ hne => (hne (by simp [pivot, h0])).elim⟩
    have h1 := (special_weight hp3 hm).2 hz
    refine ⟨h1.trans (one_le_pow₀ hpq.le), fun hr1 _ => h1.trans_lt ?_⟩
    apply one_lt_pow₀ hpq
    intro hd
    rw [hd, Nat.mul_zero] at hl
    omega
  have hb := ordinary_lag hp3 hj he (d := crossed p m j) (by omega)
  have hs : padicNorm p (weight m j) ≤ (p : ℚ) ^ padicValNat p j := by
    unfold weight
    rw [denominator_norm _ (by omega : 0 < j)]
    exact mul_le_of_le_one_left (by positivity) (padicNorm.of_nat _)
  refine ⟨hs.trans (pow_le_pow_right₀ hpq.le hb.1), fun hr1 hne => hs.trans_lt ?_⟩
  apply pow_lt_pow_right₀ hpq
  apply hb.2 (by omega)
  by_contra! he0
  rw [Nat.eq_zero_of_le_zero he0, Nat.mul_zero] at hl
  apply hne
  simp [pivot, show m % p ≠ 0 by omega, show j = 2 by omega]

end AtomPerturbations.Power
