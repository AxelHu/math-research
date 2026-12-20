import TwoStrips.Image

/-!
# Specializing the strip obstruction to reduced denominators
-/

open Polynomial Real
open scoped Polynomial

namespace TwoStrips
noncomputable section

variable {P Q d a b D L m n : ℕ} {U V : ℤ} {p : ℤ[X]} {x : ℝ}

theorem negative_unit (h : b.Coprime P) : IsCoprime (b : ℤ) (-(P : ℤ)) :=
  IsCoprime.neg_right (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact h))

theorem grid_unit (h : b.Coprime (P+1)) : IsCoprime (b : ℤ) (-(P : ℤ)-1) := by
  rw [show -(P : ℤ)-1 = -((P+1 : ℕ) : ℤ) by push_cast; ring]
  exact negative_unit h

theorem multiplier_unit (hU : IsCoprime (b : ℤ) U)
    (hcrit : a = 2 → IsCoprime (b : ℤ) (U-1)) :
    IsCoprime (b : ℤ) (liftMultiplier a U ^ n) := by
  apply IsCoprime.pow_right
  unfold liftMultiplier
  split
  next h =>
    rw [show (1 : ℤ)-U = -(U-1) by ring]
    exact hU.mul_right (hcrit h).neg_right
  next => exact hU

theorem rational_obstruction (ha : 2 ≤ a) (hb : 2 ≤ b) (hbd : b ∣ d)
    (hUV : (a : ℤ)*U = 1+V) (hU : IsCoprime (b : ℤ) U)
    (hcrit : a = 2 → IsCoprime (b : ℤ) (U-1))
    (ht : scale a ≤ log (2*(b : ℝ)))
    (h : LeastRelation a b U p)
    (hcost : weight a p ^ 2 ≤ 64*log (2*(b : ℝ))*scale a)
    (hm : m = stripWidth a (weight a p))
    (hL : L = windowLength (log (2*(b : ℝ))) (weight a p))
    (hn : m ≤ n) (hn' : n ≤ m+1)
    {X : GridValues} (hx : Lifts U V x X) (hd : HasOrder d x)
    (hD : 0 < D) (hDb : D ≤ 4*b^2)
    (hclear : (d : ℤ) ∣ (D : ℤ)*liftMultiplier a U^n)
    (hrec : (d : ℤ) ∣ p.eval U * liftMultiplier a U^n) :
    ¬ GoodStrips a L m X := by
  apply no_good_strips ha hb hUV hU hcrit ht h hcost hm hL hn hn' hx rfl hD hDb
  · simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, mul_assoc] using (hd _).mpr hclear
  · intro t hi
    have ht' : (d : ℤ) ∣ t*liftMultiplier a U^n :=
      (hd _).mp (by simpa only [Int.cast_mul, Int.cast_pow, mul_assoc] using hi)
    exact (multiplier_unit hU hcrit).dvd_of_dvd_mul_right
      ((show (b : ℤ) ∣ d by exact_mod_cast hbd).trans ht')
  · simpa only [Int.cast_mul, Int.cast_pow, mul_assoc] using (hd _).mpr hrec

/-- A pointwise result, independent of invariance, for the prime-to-grid
window. The axes and the widths do not depend on the numerator. -/
theorem prime_to_grid_obstruction (ha : 2 ≤ a) (hd : 2 ≤ d)
    (hP : d.Coprime P) (hgrid : a = 2 → d.Coprime (P+1))
    (ht : scale a ≤ log (2*(d : ℝ)))
    (h : LeastRelation a d (-(P : ℤ)) p)
    (hcost : weight a p ^ 2 ≤ 64*log (2*(d : ℝ))*scale a)
    (hm : m = stripWidth a (weight a p))
    (hL : L = windowLength (log (2*(d : ℝ))) (weight a p))
    (hx : HasOrder d x) : 1 ≤ charge P (a*P+1) a L m x := by
  by_contra! hsmall
  have hUV : (a : ℤ) * (-(P : ℤ)) = 1 + (-((a*P+1 : ℕ) : ℤ)) := by push_cast; ring
  exact rational_obstruction ha hd (dvd_refl d) hUV (negative_unit hP)
    (fun h => grid_unit (hgrid h)) ht h hcost hm hL (le_refl m) (by omega)
    (orbit_lifts _ _ x) hx (by omega : 0 < d) (by nlinarith)
    (dvd_mul_right _ _) (dvd_mul_of_dvd_left h.divides _) (good_of_low_charge hsmall)

namespace OrbitLaw

variable {Ω : Type} [Fintype Ω] (μ : OrbitLaw P Q d Ω)

theorem image_zero {u : ℤ} (h : (d : ℤ) ∣ u) : μ.imageEnergy u = 0 := by
  have he : ∀ i, sqDist ((u : ℝ)*μ.point i) = 0 := by
    intro i
    have hi := (μ.order i u).mpr h
    have hz := sqDist_circle ((u : ℝ)*μ.point i) 0 (by simpa using hi)
    simpa [sqDist, centered] using hz
  simp [imageEnergy, mean, he]

theorem denominator_unit {g : ℕ} (hd : 0 < d)
    (h : ∀ f, CircleFunction f → μ.mean (fun x => f (g*x)) = μ.mean f) :
    d.Coprime g := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let t := d.gcd g
  let u := d / t
  have ht : 0 < t := Nat.gcd_pos_of_pos_left g hd
  have ht₁ : 1 < t := by unfold t at *; omega
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d g)) ht
  have hu' : u < d := Nat.div_lt_self hd ht₁
  have hnot : ¬ (d : ℤ) ∣ (u : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    exact fun hh => hu'.not_ge (Nat.le_of_dvd hu hh)
  have hu₁ : d ∣ u*g := by
    have he : u*t = d := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    exact he ▸ (mul_dvd_mul_left u (Nat.gcd_dvd_right d g))
  have hh := h _ (sqDist_circle.scale (u : ℤ))
  have he : μ.imageEnergy ((u : ℤ)*g) = μ.imageEnergy u := by
    simpa [imageEnergy, mul_assoc] using hh
  rw [μ.image_zero (by exact_mod_cast hu₁)] at he
  have hs := μ.image_separation hd (dvd_mul_right _ _) hnot
  rw [← he, mul_zero] at hs
  norm_num at hs

include μ in
theorem unit_P (hd : 0 < d) : d.Coprime P :=
  μ.denominator_unit hd μ.invP

include μ in
theorem unit_Q (hd : 0 < d) : d.Coprime Q :=
  μ.denominator_unit hd μ.invQ

end OrbitLaw
end
end TwoStrips
