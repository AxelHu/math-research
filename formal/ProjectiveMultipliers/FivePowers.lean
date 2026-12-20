import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A five-sample test for a nonreal trace square along powers of
a loxodromic matrix. All quantities here are complex scalars. -/

noncomputable section

namespace ProjectiveMultipliers

open scoped ComplexConjugate

private def diff (x : ℂ) (f : ℕ → ℂ) (j : ℕ) : ℂ := f (j+1) - x*f j

private def geom (a x : ℂ) (j : ℕ) : ℂ := a*x^j

private theorem diff_geom (a x y : ℂ) :
    diff y (geom a x) = geom ((x-y)*a) x := by
  funext j
  simp only [diff, geom, pow_succ]
  ring

private theorem diff_add (x : ℂ) (f g : ℕ → ℂ) :
    diff x (f+g) = diff x f + diff x g := by
  funext j
  simp only [diff, Pi.add_apply]
  ring

private theorem diff_zero {n : ℕ} {f : ℕ → ℂ} (x : ℂ)
    (h : ∀ j < n+1, f j = 0) : ∀ j < n, diff x f j = 0 := by
  intro j hj
  rw [diff, h (j+1) (Nat.succ_lt_succ hj), h j (Nat.lt_succ_of_lt hj), mul_zero, sub_zero]

/-- The other four bases need not be distinct from each other. -/
theorem five_samples {a b c d e x y z u v : ℂ}
    (ha : a ≠ 0) (hy : x ≠ y) (hz : x ≠ z) (hu : x ≠ u) (hv : x ≠ v) :
    ∃ j < 5, a*x^j + b*y^j + c*z^j + d*u^j + e*v^j ≠ 0 := by
  by_contra hall
  push Not at hall
  let f := geom a x + geom b y + geom c z + geom d u + geom e v
  have hf : ∀ j < 5, f j = 0 := hall
  have h := diff_zero (n := 1) v (diff_zero u (diff_zero z (diff_zero y hf))) 0 (by decide)
  simp only [f, diff_add, diff_geom, Pi.add_apply, geom, pow_zero, mul_one, sub_self,
    mul_zero, zero_mul, add_zero] at h
  exact (mul_ne_zero (sub_ne_zero.mpr hv)
    (mul_ne_zero (sub_ne_zero.mpr hu)
      (mul_ne_zero (sub_ne_zero.mpr hz)
        (mul_ne_zero (sub_ne_zero.mpr hy) ha)))) h

/-- A loxodromic eigenvalue ratio with nonreal argument modulo π
prevents all five successive trace squares from being real. -/
theorem nonreal_five {A z : ℂ} (B : ℂ) (hA : A ≠ 0) (hz : 1 < ‖z‖)
    (hrot : z^2 ≠ conj (z^2)) :
    ∃ j < 5, (A*z^j + B*z⁻¹^j)^2 ≠ conj ((A*z^j + B*z⁻¹^j)^2) := by
  have hz0 : z ≠ 0 := by
    intro he
    rw [he, norm_zero] at hz
    exact (not_lt_of_ge zero_le_one) hz
  have ht : 1 < ‖z^2‖ := by
    rw [norm_pow]
    exact one_lt_pow₀ hz (by decide)
  have h1 : z^2 ≠ 1 := by
    intro h
    rw [h, norm_one] at ht
    exact lt_irrefl _ ht
  have h2 : z^2 ≠ (z^2)⁻¹ := by
    apply ne_of_apply_ne (fun w : ℂ => ‖w‖)
    rw [norm_inv]
    exact (lt_trans (inv_lt_one_of_one_lt₀ ht) ht).ne'
  have h3 : z^2 ≠ conj ((z^2)⁻¹) := by
    apply ne_of_apply_ne (fun w : ℂ => ‖w‖)
    rw [Complex.norm_conj, norm_inv]
    exact (lt_trans (inv_lt_one_of_one_lt₀ ht) ht).ne'
  obtain ⟨j, hj, h⟩ := five_samples (b := B^2) (c := 2*A*B - conj (2*A*B))
    (d := -conj (A^2)) (e := -conj (B^2)) (pow_ne_zero 2 hA) h2 h1 hrot h3
  refine ⟨j, hj, ?_⟩
  have hs : (A*z^j + B*z⁻¹^j)^2 =
      A^2*(z^2)^j + B^2*((z^2)⁻¹)^j + 2*A*B := by
    have hzj : z^j*(z⁻¹)^j = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
    rw [← inv_pow, pow_right_comm z 2 j, pow_right_comm z⁻¹ 2 j]
    calc
      _ = (A*z^j)^2 + (B*z⁻¹^j)^2 + 2*A*B*(z^j*(z⁻¹)^j) := by ring
      _ = _ := by rw [hzj]; ring
  intro he
  rw [hs] at he
  simp only [map_add, map_mul, map_pow, map_ofNat] at he
  apply h
  simp only [one_pow, mul_one, map_mul, map_pow, map_ofNat]
  linear_combination he

/-- In determinant-one coordinates the attracting multiplier m
satisfies the trace identity below. A nonreal trace square rules out real m. -/
theorem multiplier_nonreal {m t : ℂ} (ht : t = 2 + m + m⁻¹) (h : t ≠ conj t) :
    m ≠ conj m := by
  intro hm
  apply h
  rw [ht, map_add, map_add, map_ofNat, map_inv₀]
  rw [← hm]

end ProjectiveMultipliers
