import FibreEntropy.Polynomials

/-!
# Clearing denominators after one successful projection

All identities are stated for arbitrary real representatives. The
denominator used at each step may strictly exceed the order of the point.
-/

open TwoStrips

namespace FibreEntropy
noncomputable section

variable {d b : ℕ} {x : ℝ} {M K : ℤ}

theorem int_combine (hd : IntegralReal ((d : ℝ)*x))
    (hM : IntegralReal ((M : ℝ)*x)) (c e : ℤ) :
    IntegralReal ((((c * d + e * M : ℤ) : ℝ))*x) := by
  obtain ⟨a, ha⟩ := hd
  obtain ⟨b, hb⟩ := hM
  refine ⟨c*a + e*b, ?_⟩
  push_cast
  rw [← ha, ← hb]
  ring

theorem int_cancel (hc : IsCoprime (d : ℤ) K)
    (hd : IntegralReal ((d : ℝ)*x)) (hK : IntegralReal ((K : ℝ)*x)) :
    IntegralReal x := by
  obtain ⟨u, v, he⟩ := hc
  have h := int_combine hd hK u v
  rwa [he, Int.cast_one, one_mul] at h

theorem int_gcd (hd : IntegralReal ((d : ℝ)*x)) (hM : IntegralReal ((M : ℝ)*x)) :
    IntegralReal (((d.gcd M.natAbs : ℕ) : ℝ)*x) := by
  have hb : IntegralReal (((M.natAbs : ℕ) : ℝ)*x) := by
    rcases Int.natAbs_eq M with h|h
    · rwa [h, Int.cast_natCast] at hM
    · obtain ⟨n, hn⟩ := hM
      rw [h, Int.cast_neg, Int.cast_natCast, neg_mul] at hn
      exact ⟨-n, by rw [Int.cast_neg, ← hn, neg_neg]⟩
  let b := M.natAbs
  have h := int_combine hd (M := (b : ℤ)) (by rw [Int.cast_natCast]; exact hb) (d.gcdA b) (d.gcdB b)
  rw [mul_comm _ (d : ℤ), mul_comm _ (b : ℤ), ← Nat.gcd_eq_gcd_ab, Int.cast_natCast] at h
  exact h

theorem int_multiple (hd : IntegralReal ((d : ℝ)*x)) (hM : (d : ℤ) ∣ M) :
    IntegralReal ((M : ℝ)*x) := by
  obtain ⟨b, rfl⟩ := hM
  obtain ⟨n, hn⟩ := hd
  refine ⟨b*n, ?_⟩
  push_cast
  rw [← hn]
  ring

theorem clear_projection (hpos : 0 < d) (hd : IntegralReal ((d : ℝ)*x)) (M K : ℤ) :
    IntegralReal ((residual d M.natAbs : ℝ) * ((M : ℝ) * ((K : ℝ)*x))) := by
  have hmul : (d : ℤ) ∣ M * (residual d M.natAbs : ℤ) := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    exact (residual_dvd_iff hpos).mp (dvd_refl _)
  have h := int_multiple hd (dvd_mul_of_dvd_left hmul K)
  push_cast at h
  convert h using 1
  ring

theorem remove_projection (hc : IsCoprime (d : ℤ) K)
    (hd : IntegralReal ((d : ℝ)*x))
    (hi : IntegralReal ((M : ℝ)*((K : ℝ)*x))) :
    IntegralReal (((d.gcd M.natAbs : ℕ) : ℝ)*x) := by
  have hm := int_multiple hd (dvd_mul_right (d : ℤ) M)
  push_cast at hm
  rw [mul_assoc] at hm
  rw [mul_left_comm] at hi
  exact int_gcd hd (int_cancel hc hm hi)

end
end FibreEntropy
