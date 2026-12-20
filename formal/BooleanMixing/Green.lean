import BooleanMixing.Fourier
import Mathlib.NumberTheory.ZetaValues

noncomputable section
namespace BooleanMixing

open Set MeasureTheory

def greenWeight (i : ℕ) (y : ℝ) : ℝ :=
  wave i y / (((i : ℝ) + 1)^2 * Real.pi^2)

theorem green_nonneg (i : ℕ) (y : ℝ) : 0 ≤ greenWeight i y := by
  apply div_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
  positivity

theorem wave_reflect (i : ℕ) (x : ℝ) : wave i (1-x) = wave i x := by
  rw [wave, mul_sub, mul_one, wave]
  have h : frequency i = ((i+1 : ℕ) : ℝ) * (2 * Real.pi) := by simp [frequency]
  rw [h, Real.cos_nat_mul_two_pi_sub]

/-- The Bernoulli polynomial of degree two is the periodic Green kernel. -/
theorem green_sum {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun i => greenWeight i x) (x*(1-x)) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  have htwo := bernoulliFun_two x
  unfold bernoulliFun at htwo
  rw [Nat.mul_one, htwo] at h
  have hs := (hasSum_zeta_two.sub h).div_const (Real.pi^2)
  have ht := (hasSum_nat_add_iff' 1).mpr hs
  convert ht using 1
  · funext i
    simp only [greenWeight, wave, frequency, Nat.cast_add, Nat.cast_one]
    rw [show ((i : ℝ)+1)*(2*Real.pi) = 2*Real.pi*((i : ℝ)+1) by ring]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · norm_num [Nat.factorial, Finset.sum_range_one]
    field_simp [Real.pi_ne_zero]
    ring

theorem green_pair (i : ℕ) (x y : ℝ) :
    greenWeight i y * wave i x =
      greenWeight i x + greenWeight i y -
        (greenWeight i (x-y) + greenWeight i (x+y)) / 2 := by
  unfold greenWeight wave
  rw [mul_sub (frequency i), mul_add (frequency i), Real.cos_sub, Real.cos_add]
  ring

theorem green_abs (i : ℕ) (x : ℝ) :
    greenWeight i |x| = greenWeight i x := by
  unfold greenWeight wave
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]

/-- Symmetric Green kernel, with the parameter in the left half. -/
def tent (x y : ℝ) := min (min x (1-x)) y

theorem green_left {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) (1/2)) (hy : y ∈ Icc (0 : ℝ) (1/2)) :
    HasSum (fun i => greenWeight i y * wave i x) (min x y) := by
  obtain ⟨hx0,hx1⟩ := hx
  obtain ⟨hy0,hy1⟩ := hy
  have hm := green_sum (x := |x-y|) ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hp := green_sum (x := x+y) ⟨by linarith, by linarith⟩
  have ha := green_sum (x := x) ⟨hx0, by linarith⟩
  have hb := green_sum (x := y) ⟨hy0, by linarith⟩
  convert (ha.add hb).sub ((hm.add hp).div_const 2) using 1
  · funext i
    rw [green_abs, green_pair]
  · rcases le_total x y with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring

theorem green_tent {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) (1/2)) :
    HasSum (fun i => greenWeight i y * wave i x) (tent x y) := by
  unfold tent
  obtain ⟨hx0,hx1⟩ := hx
  rcases le_total x (1-x) with h | h
  · rw [min_eq_left h]
    exact green_left ⟨hx0, by linarith⟩ hy
  · rw [min_eq_right h]
    simpa only [wave_reflect] using
      green_left (x := 1-x) ⟨by linarith, by linarith⟩ hy

end BooleanMixing
