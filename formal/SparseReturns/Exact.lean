import SparseReturns.Valuation
import SparseReturns.Translations

/-! # Exact denominator under the difference operator -/

open TwoStrips

namespace SparseReturns
noncomputable section

def Exact (d : ℕ) (y : ℝ) : Prop :=
  ∀ n : ℕ, IntegralReal (n*y) ↔ d ∣ n

variable {d g h r c m a : ℕ} {y z : ℝ}

theorem exact_fraction (hd : 0 < d) (ha : d.Coprime a) :
    Exact d ((a:ℝ)/d) := by
  intro n
  have hp : 0 < (d:ℝ) := by positivity
  constructor
  · rintro ⟨k,hk⟩
    apply ha.dvd_of_dvd_mul_right
    rw [← Int.natCast_dvd_natCast]
    refine ⟨k, ?_⟩
    apply Int.cast_injective (α := ℝ)
    rw [← mul_div_assoc, div_eq_iff hp.ne'] at hk
    push_cast
    rw [hk,mul_comm]
  · rintro ⟨t,rfl⟩
    refine ⟨(t:ℤ)*a, ?_⟩
    push_cast
    field_simp

theorem quotient_grid (hd : 0 < d) (n c : ℕ) :
    d ∣ n*c ↔ d/d.gcd c ∣ n := by
  have hp := Nat.gcd_pos_of_pos_left c hd
  have ha := Nat.gcd_dvd_left d c
  have hb := Nat.gcd_dvd_right d c
  constructor
  · intro he
    apply (Nat.coprime_div_gcd_div_gcd hp).dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_right hp
    rwa [Nat.div_mul_cancel ha, mul_assoc, Nat.div_mul_cancel hb]
  · intro he
    have ht := Nat.mul_dvd_mul he hb
    rwa [Nat.div_mul_cancel ha] at ht

theorem Exact.integral (hy : Exact d y) : IntegralReal (d*y) :=
  (hy d).mpr (dvd_refl _)

theorem Exact.reduce (hy : Exact d y) (hd : 0 < d) (c : ℕ) :
    Exact (d / d.gcd c) (c*y) := by
  intro n
  rw [← mul_assoc, ← Nat.cast_mul, hy, quotient_grid hd]

theorem Exact.projection (hy : Exact d y) (hd : 0 < d)
    (hg : 1 < g) (h r : ℕ) :
    Exact (smaller d g h r) (((g:ℝ)^r - 1)^h * y) := by
  have ht := hy.reduce hd ((g^r-1)^h)
  rw [Nat.cast_pow, Nat.cast_sub (Nat.one_le_pow r g (by omega)), Nat.cast_pow,
    Nat.cast_one] at ht
  exact ht

theorem StepData.separate (s : StepData d g) (hm : m ∣ d)
    (hcop : m.Coprime g) (hz : Exact m z) {i j : ℕ}
    (hi : i < j) (hj : core d g * j < m) :
    Int.fract ((g:ℝ)^i*z) ≠ Int.fract ((g:ℝ)^j*z) := by
  intro he
  have hgt : g^i ≤ g^j := Nat.pow_le_pow_right (by have := s.act; omega) hi.le
  have hdvd : m ∣ g^j - g^i := by
    apply (hz _).mp
    rw [Nat.cast_sub hgt, sub_mul, Nat.cast_pow, Nat.cast_pow]
    exact Int.fract_eq_fract.mp he.symm
  have hp : m ∣ g^(j-i)-1 := by
    apply (hcop.pow_right i).dvd_of_dvd_mul_left
    rwa [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hi.le]
  have ht := s.period hm (show 0 < j-i by omega) hp
  have hb := Nat.le_of_dvd (mul_pos s.core_pos (show 0 < j-i by omega)) ht
  exact (not_le.mpr hj) (hb.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))

end
end SparseReturns
