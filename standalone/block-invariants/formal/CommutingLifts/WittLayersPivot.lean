module
public import CommutingLifts.WittLayersIntegral
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Valuations of the two localizations and the choice of a common divisor
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittLayers

open Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Type*}

/-- The truncation exponents are p^e r, and z is primitive at p. -/
structure Ray (p : ℕ) (J : Type*) where
  e : J → ℕ
  r : J → ℕ
  z : J → ℕ
  primeTo : ∀ i, (r i).Coprime p
  pos : ∀ i, 0 < z i
  primitive : ∃ j, ¬p ∣ z j

namespace Ray

variable (Z : Ray p J)

def exponent (i : J) := p ^ Z.e i * Z.r i

def passive (s : ℕ) (i : J) := Z.exponent i ∣ weight p Z.z s i

def stop (a : ℕ) : Prop := ∃ i, Z.r i ∣ Z.z i ∧ Z.e i = a

/-- Truncated height. In particular, rays which never stop have height s. -/
def ht (s : ℕ) : ℕ :=
  if h : ∃ a, Z.stop a then min s (Nat.find h) else s

def value (s : ℕ) (i : J) : ℕ × ℕ :=
  if Z.passive s i then (Z.e i, Z.e i) else
    (multiplicity p (weight p Z.z s i), multiplicity p (weight p Z.z (s+1) i))

theorem valuation (s : ℕ) (i : J) :
    multiplicity p (weight p Z.z s i) = s + multiplicity p (Z.z i) := by
  rw [weight, Nat.multiplicity_mul (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    (Z.pos i).ne', Nat.multiplicity_prime_pow]

omit [Fact p.Prime] in
theorem passive_left {s : ℕ} {i : J} (h : Z.passive s i) : Z.r i ∣ Z.z i := by
  apply ((Z.primeTo i).pow_right s).dvd_mul_left.mp
  exact dvd_trans (dvd_mul_left _ _) h

omit [Fact p.Prime] in
theorem passive_right {s : ℕ} {i : J} (hr : Z.r i ∣ Z.z i) (he : Z.e i ≤ s) :
    Z.passive s i :=
  mul_dvd_mul (pow_dvd_pow p he) hr

theorem passive_le {s : ℕ} {i : J} (h : Z.passive s i) :
    Z.e i ≤ s + multiplicity p (Z.z i) := by
  rw [← Z.valuation s]
  apply (multiplicity_dvd_iff_le
    (mul_ne_zero (pow_ne_zero s (Fact.out : p.Prime).ne_zero) (Z.pos i).ne')).mp
  exact dvd_trans (dvd_mul_right _ _) h

omit [Fact p.Prime] in
theorem ht_le (s : ℕ) : Z.ht s ≤ s := by
  unfold ht
  split <;> simp

omit [Fact p.Prime] in
theorem ht_stop (s : ℕ) {a : ℕ} (ha : Z.stop a) : Z.ht s ≤ a := by
  have h : ∃ a, Z.stop a := ⟨a, ha⟩
  rw [ht, dite_eq_left h]
  exact (min_le_right _ _).trans (Nat.find_min' h ha)

theorem divides (s : ℕ) (i : J) : (Z.ht s, Z.ht (s+1)) ≤ Z.value s i := by
  rw [value]
  split
  next h =>
    have hh : Z.stop (Z.e i) := ⟨i, Z.passive_left h, rfl⟩
    exact ⟨Z.ht_stop _ hh, Z.ht_stop _ hh⟩
  next =>
    rw [Z.valuation, Z.valuation]
    exact ⟨(Z.ht_le _).trans (Nat.le_add_right _ _), (Z.ht_le _).trans (Nat.le_add_right _ _)⟩

theorem active_pivot {s : ℕ} (h : ∀ i, Z.r i ∣ Z.z i → s < Z.e i) :
    ∃ j, Z.value s j = (s, s+1) := by
  obtain ⟨j, hj⟩ := Z.primitive
  have hz := multiplicity_eq_zero_of_not_dvd hj
  have hn : ¬Z.passive s j := fun hh => (h j (Z.passive_left hh)).not_ge
    (by simpa [hz] using Z.passive_le hh)
  exact ⟨j, by rw [value, ite_eq_right hn, Z.valuation, Z.valuation, hz, add_zero, add_zero]⟩

theorem pivot (s : ℕ) : ∃ j, Z.value s j = (Z.ht s, Z.ht (s+1)) := by
  unfold ht
  split
  next h =>
    by_cases hc : Nat.find h ≤ s
    · obtain ⟨i, hi, he⟩ := Nat.find_spec h
      refine ⟨i, ?_⟩
      rw [value, ite_eq_left (Z.passive_right hi (he.symm ▸ hc)), he,
        min_eq_right hc, min_eq_right (by omega)]
    · rw [min_eq_left (by omega), min_eq_left (by omega)]
      exact Z.active_pivot fun i hi => by
        have hle := Nat.find_min' h (show Z.stop (Z.e i) from ⟨i, hi, rfl⟩)
        omega
  next h =>
    exact Z.active_pivot fun i hi => (h ⟨Z.e i, i, hi, rfl⟩).elim

end Ray

end WittLayers

end
end CommutingLifts
