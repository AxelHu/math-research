import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! Arithmetic of the inverse branches in Preprint 232. A single prime
of p missing from q separates the rows, even when p and q share other
primes. All bounds hold for every column index. -/

namespace EntropyTangents

open Finset

def depth (q d : ℕ) : ℕ := (q + 2) * d

def freq (p q h i j : ℕ) : ℕ := p^i * (h * q^j)

structure Window (p q ℓ h d : ℕ) : Prop where
  pmin : 2 ≤ p
  qmin : 2 ≤ q
  prime : ℓ.Prime
  divides : ℓ ∣ p
  missing : ¬ ℓ ∣ q
  hpos : 0 < h
  hsmall : h < 2^d

namespace Window
variable {p q ℓ h d i i' j j' J : ℕ} (w : Window p q ℓ h d)
include w

theorem dpos : 0 < d := by
  have hh := w.hsmall
  have h₀ := w.hpos
  by_contra! hd
  have : d = 0 := by omega
  simp [this] at hh
  omega

/-- Removing the common p row and the prime part of h leaves q*d powers
of the missing prime in the modulus. -/
theorem strip (hi : i < d) {u v : ℕ}
    (he : p^i * (h*u) ≡ p^i * (h*v) [MOD p ^ depth q d]) :
    u ≡ v [MOD ℓ ^ (q*d)] := by
  obtain ⟨r, h₀, hn, heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    w.hpos.ne' ℓ w.prime.ne_one
  have hr : r < d := by
    by_contra! hr
    have hdvd : ℓ^d ∣ h := heq ▸ (pow_dvd_pow ℓ hr).trans (dvd_mul_right _ _)
    exact (Nat.not_dvd_of_pos_of_lt w.hpos
      (w.hsmall.trans_le (Nat.pow_le_pow_left w.prime.two_le _))) hdvd
  have hp : p ≠ 0 := by have := w.pmin; omega
  have hsize : i + (r + q*d) ≤ depth q d := by
    unfold depth
    rw [Nat.add_mul]
    omega
  have hdvd : p^i * (ℓ^r * ℓ^(q*d)) ∣ p ^ depth q d := by
    rw [← pow_add]
    refine dvd_trans (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd w.divides _)) ?_
    rw [← pow_add]
    exact pow_dvd_pow p hsize
  have he' := Nat.ModEq.mul_left_cancel' (pow_ne_zero i hp) (he.of_dvd hdvd)
  rw [heq, mul_assoc, mul_assoc] at he'
  have hc := Nat.ModEq.mul_left_cancel' (pow_ne_zero r w.prime.ne_zero) he'
  exact hc.cancel_left_of_coprime ((w.prime.coprime_iff_not_dvd.mpr hn).pow_left _)

/-- No term lies in the zero residue class. -/
theorem nonzero (hi : i < d) (j : ℕ) :
    ¬ p ^ depth q d ∣ freq p q h i j := by
  intro hz
  have hzero : p^i * (h * q^j) ≡ p^i * (h * 0) [MOD p ^ depth q d] := by
    simpa [freq] using hz.modEq_zero_nat
  have hu := Nat.modEq_zero_iff_dvd.mp (w.strip hi hzero)
  have hq : 0 < q := by have := w.qmin; omega
  have hℓ : ℓ ∣ q^j :=
    (dvd_pow_self ℓ (Nat.mul_pos hq w.dpos).ne').trans hu
  exact w.missing (w.prime.dvd_of_dvd_pow hℓ)

theorem separate (hi : i < d) (hlt : i < i') (j j' : ℕ) :
    ¬ freq p q h i j ≡ freq p q h i' j' [MOD p ^ depth q d] := by
  intro he
  let r := i' - i
  have hr : 0 < r := Nat.sub_pos_of_lt hlt
  have hi' : i' = i + r := (Nat.add_sub_of_le hlt.le).symm
  unfold freq at he
  rw [hi', pow_add, mul_assoc, mul_left_comm (p ^ r) h] at he
  have hc := w.strip hi he
  have hq : 0 < q := by have := w.qmin; omega
  have hm : ℓ ∣ ℓ^(q*d) := dvd_pow_self ℓ (Nat.mul_pos hq w.dpos).ne'
  have hr' : ℓ ∣ p^r * q^j' :=
    dvd_mul_of_dvd_left (w.divides.trans (dvd_pow_self _ hr.ne')) _
  exact w.missing (w.prime.dvd_of_dvd_pow ((hc.dvd_iff hm).mpr hr'))

theorem same_row (hi : i < d) (hi' : i' < d)
    (he : freq p q h i j ≡ freq p q h i' j' [MOD p ^ depth q d]) : i = i' := by
  rcases lt_trichotomy i i' with h₁ | h₁ | h₁
  · exact False.elim (w.separate hi h₁ j j' he)
  · exact h₁
  · exact False.elim (w.separate hi' h₁ j' j he.symm)

/-- Columns in one residue class are separated by at least d. -/
theorem spaced (hi : i < d) (hjj : j < j')
    (he : freq p q h i j ≡ freq p q h i j' [MOD p ^ depth q d]) :
    j + d ≤ j' := by
  have hc := w.strip hi he
  have hp := w.prime.two_le
  have hq := w.qmin
  have hcop := w.prime.coprime_iff_not_dvd.mpr w.missing
  let r := j' - j
  have hr : 0 < r := Nat.sub_pos_of_lt hjj
  have hj' : j' = j + r := (Nat.add_sub_of_le hjj.le).symm
  rw [hj', pow_add] at hc
  have hu : 1 ≡ q^r [MOD ℓ^(q*d)] := by
    apply Nat.ModEq.cancel_left_of_coprime (hcop.pow (q*d) j)
    simpa using hc
  by_contra! ht
  have hrd : r < d := by omega
  have hlt : q^r < ℓ^(q*d) := by
    rw [pow_mul]
    exact (Nat.pow_lt_pow_right (by omega : 1 < q) hrd).trans_le
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp q)) _)
  have hlow : 1 < q^r := one_lt_pow₀ (by omega : 1 < q) hr.ne'
  exact hlow.ne (hu.eq_of_lt_of_lt (hlow.trans hlt) hlt)

theorem capacity (hi : i < d) (J a : ℕ) :
    ((range J).filter fun j => freq p q h i j % p ^ depth q d = a).card ≤
      J / d + 1 := by
  let s := (range J).filter fun j => freq p q h i j % p ^ depth q d = a
  have hsep : ∀ {u v}, u ∈ s → v ∈ s → u < v → u / d < v / d := by
    intro u v hu hv huv
    have he : freq p q h i u ≡ freq p q h i v [MOD p ^ depth q d] :=
      (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    have hgap := w.spaced hi huv he
    have hd : (u+d)/d ≤ v/d := Nat.div_le_div_right hgap
    rw [Nat.add_div_right _ w.dpos] at hd
    exact hd
  have hmap : Set.MapsTo (fun j => j / d) (↑s : Set ℕ) ↑(range (J / d + 1)) := by
    intro u hu
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_range.mp (mem_filter.mp hu).1).le))
  have hinj : Set.InjOn (fun j => j / d) (↑s : Set ℕ) := by
    intro u hu v hv he
    rcases lt_trichotomy u v with h₁ | h₁ | h₁
    · exact False.elim ((hsep hu hv h₁).ne he)
    · exact h₁
    · exact False.elim ((hsep hv hu h₁).ne he.symm)
  simpa using card_le_card_of_injOn _ hmap hinj

end Window
end EntropyTangents
