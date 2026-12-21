import AtomPerturbations.PowerDivisors

/-! # Nonvanishing in the scalar two-atom equation

The coefficient of xⁿ in M(-2x) is indexed by m = n + 2.  We write the
recurrence after formal integration, so that the only division on the
lag j - 1 is by j.  The proof uses a unique term of largest p-adic norm
at m congruent to 0 or 1 modulo p, starting with the source at m = p.
-/

namespace AtomPerturbations.Power
open Finset

def source (m : ℕ) : ℚ := (if Even m then 2 else -2 : ℚ) / m

/-- Index m = n + 2 in the integrated recurrence. Values before index
two are unused. -/
def scalar (m : ℕ) : ℚ :=
  source m - ∑ j ∈ (Ico 2 m).attach,
    weight m j.1 * scalar (m + 1 - j.1)
termination_by m
decreasing_by
  obtain ⟨hl,hu⟩ := mem_Ico.mp j.2
  omega

theorem scalar_eq (m : ℕ) :
    scalar m = source m - ∑ j ∈ Ico 2 m, weight m j * scalar (m + 1 - j) := by
  rw [scalar]
  congr 1
  exact sum_attach _ (fun j => weight m j * scalar (m + 1 - j))

variable {p m j : ℕ} [hp : Fact p.Prime]

private theorem source_norm (hp3 : 3 ≤ p) (hm : 0 < m) :
    padicNorm p (source m) = (p : ℚ) ^ padicValNat p m := by
  have h : padicNorm p 2 = 1 := by
    exact_mod_cast (padicNorm.nat_eq_one_iff (p := p) 2).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) hp3)
  unfold source
  rw [denominator_norm _ hm]
  split
  · rw [h, one_mul]
  · rw [padicNorm.neg, h, one_mul]

/-- Relative to the scale of its block, a coefficient is bounded by
one.  Equality is forced at each of the first two residues after the
initial block. -/
def Block (p m : ℕ) : Prop :=
  padicNorm p (scalar m) ≤ (p : ℚ) ^ (m / p) ∧
    (p ≤ m → m % p ≤ 1 → padicNorm p (scalar m) = (p : ℚ) ^ (m / p))

private theorem term_bounds (hp3 : 3 ≤ p) (hj : j ∈ Ico 2 m)
    (hb : Block p (m + 1 - j)) :
    padicNorm p (weight m j * scalar (m + 1 - j)) ≤ (p : ℚ) ^ (m / p) ∧
    (m % p ≤ 1 → j ≠ pivot p m →
      padicNorm p (weight m j * scalar (m + 1 - j)) < (p : ℚ) ^ (m / p)) := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp hj
  have h := weight_norm hp3 hl hu
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp.out.pos
  rw [padicNorm.mul, ← crossed_add (p := p) (m := m) hl, pow_add]
  have hle := mul_le_mul_of_nonneg_left hb.1 (padicNorm.nonneg (p := p) (weight m j))
  exact ⟨hle.trans (mul_le_mul_of_nonneg_right h.1 (by positivity)),
    fun hr hne => hle.trans_lt (mul_lt_mul_of_pos_right (h.2 hr hne) (by positivity))⟩

private theorem pivot_norm (hp3 : 3 ≤ p) (hpm : p < m) (hr : m % p ≤ 1)
    (ih : ∀ i < m, 2 ≤ i → Block p i) :
    pivot p m ∈ Ico 2 m ∧
    padicNorm p (weight m (pivot p m) * scalar (m + 1 - pivot p m)) =
      (p : ℚ) ^ (m / p) := by
  unfold pivot
  split
  next hz =>
    obtain ⟨hc, hr', hw⟩ := lag_prime hp3 hpm hz
    have h2 : 2 ≤ m / p := by
      have he := Nat.div_add_mod m p
      by_contra! hs
      have : p * (m / p) ≤ p := by simpa using Nat.mul_le_mul_left p (show m / p ≤ 1 by omega)
      omega
    have hle : p ≤ m + 1 - p := by
      have h := Nat.mul_le_mul_left p h2
      have := Nat.mul_div_le m p
      omega
    have hb := (ih (m + 1 - p) (by omega) (by omega)).2 hle hr'.le
    have hq := crossed_add (p := p) (m := m) (j := p) (by omega)
    refine ⟨mem_Ico.mpr ⟨by omega,hpm⟩, ?_⟩
    rw [padicNorm.mul, hw, hb, ← hq, hc, pow_add, pow_one]
  next hn =>
    obtain ⟨hc, hr', hw⟩ := lag_two hp3 hpm.le (show m % p = 1 by omega)
    have hb := (ih (m + 1 - 2) (by omega) (by omega)).2 (by omega) (by omega)
    have hq := crossed_add (p := p) (m := m) (j := 2) le_rfl
    refine ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
    rw [padicNorm.mul, hw, hb, ← hq, hc, zero_add, one_mul]


private theorem sub_norm_left {x y : ℚ} (h : padicNorm p y < padicNorm p x) :
    padicNorm p (x - y) = padicNorm p x := by
  have hn : padicNorm p (-y) < padicNorm p x := by rw [padicNorm.neg]; exact h
  rw [sub_eq_add_neg, padicNorm.add_eq_max_of_ne hn.ne', max_eq_left hn.le]

theorem scalar_block (hp3 : 3 ≤ p) (hm : 2 ≤ m) : Block p m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have allTerms (j : ℕ) (hj : j ∈ Ico 2 m) :=
      term_bounds hp3 hj (ih (m + 1 - j)
        (by obtain ⟨_, _⟩ := mem_Ico.mp hj; omega)
        (by obtain ⟨_, _⟩ := mem_Ico.mp hj; omega))
    have hpq : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
    have hpos : (0 : ℚ) < (p : ℚ) ^ (m / p) := pow_pos (by linarith) _
    have hd := denominator_block hp3 (show 0 < m by omega)
    unfold Block
    rw [scalar_eq m]
    constructor
    · refine padicNorm.sub.trans (max_le ?_ ?_)
      · rw [source_norm hp3 (by omega)]
        exact pow_le_pow_right₀ hpq.le hd.1
      exact padicNorm.sum_le' (fun j hj => (allTerms j hj).1) hpos.le
    intro hpm hr
    rcases hpm.eq_or_lt with he | hlt
    · have hs : padicNorm p (source m) = (p : ℚ) ^ (m / p) := by
        subst m
        rw [source_norm hp3 hp.out.pos]
        simp [hp.out.pos]
      refine (sub_norm_left ?_).trans hs
      rw [hs]
      refine padicNorm.sum_lt' (fun j hj => (allTerms j hj).2 hr ?_) hpos
      have hu := (mem_Ico.mp hj).2
      subst m
      simp [pivot, hu.ne]
    obtain ⟨hmem, hmax⟩ := pivot_norm hp3 hlt hr ih
    let f := fun j => weight m j * scalar (m + 1 - j)
    have hs : padicNorm p (source m) < (p : ℚ) ^ (m / p) := by
      rw [source_norm hp3 (by omega)]
      exact pow_lt_pow_right₀ hpq (hd.2 hlt.le hlt.ne')
    have ht : padicNorm p (∑ j ∈ (Ico 2 m).erase (pivot p m), f j) < (p : ℚ) ^ (m / p) := by
      apply padicNorm.sum_lt' _ hpos
      intro j hj
      obtain ⟨hne, hj'⟩ := mem_erase.mp hj
      exact (allTerms j hj').2 hr hne
    have hu := padicNorm.sub (p := p) (q := source m)
      (r := ∑ j ∈ (Ico 2 m).erase (pivot p m), f j)
    have hv := hu.trans_lt (max_lt hs ht)
    change padicNorm p (f (pivot p m)) = _ at hmax
    rw [← hmax] at hv
    change padicNorm p (source m - ∑ j ∈ Ico 2 m, f j) = _
    rw [← add_sum_erase _ f hmem, add_comm (f _), ← sub_sub, ← neg_sub,
      padicNorm.neg, sub_norm_left hv, hmax]

private theorem nonzero_at_odd_prime (hp3 : 3 ≤ p) (hpM : p ≤ m)
    (hr : m % p ≤ 1) : scalar m ≠ 0 := by
  have h := (scalar_block hp3 (show 2 ≤ m by omega)).2 hpM hr
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp.out.pos
  intro hz
  rw [hz, padicNorm.zero] at h
  exact (pow_pos hpq (m / p)).ne h

/-- Every coefficient of M(-2x) is nonzero. For positive n one of
the two consecutive indices n+1 and n+2 has an odd prime divisor. -/
theorem scalar_ne_zero (n : ℕ) : scalar (n + 2) ≠ 0 := by
  cases n with
  | zero => norm_num [scalar_eq 2, source, show Even 2 from even_two]
  | succ n =>
    by_cases h : 2 ∣ n + 1 + 2
    · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n + 2 ≠ 1 by omega)
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        by_contra! hlt
        rw [show p = 2 by omega] at hd
        omega
      letI : Fact p.Prime := ⟨hp⟩
      have hle := Nat.le_of_dvd (show 0 < n + 2 by omega) hd
      have hr : (n + 1 + 2) % p = 1 := by
        rw [show n + 1 + 2 = n + 2 + 1 by omega, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hd,
          zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
      exact nonzero_at_odd_prime hp3 (by omega) hr.le
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n + 1 + 2 ≠ 1 by omega)
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      by_contra! hlt
      rw [show p = 2 by omega] at hd
      exact h hd
    letI : Fact p.Prime := ⟨hp⟩
    exact nonzero_at_odd_prime hp3 (Nat.le_of_dvd (by omega) hd)
      ((Nat.dvd_iff_mod_eq_zero.mp hd).trans_le (Nat.zero_le _))

end AtomPerturbations.Power
