import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section

open Real

namespace SmoothImages

variable {ι : Type*} [Fintype ι]

/-- Shannon entropy with the zero-mass convention of the real logarithm. -/
def entropy (p : ι → ℝ) : ℝ := -∑ i, p i * log (p i)

/-- Relative entropy on the support of a strictly positive reference law. -/
def cost (b p : ι → ℝ) : ℝ := ∑ i, b i * (log (b i) - log (p i))

def moment (p : ι → ℝ) (u : ℝ) : ℝ :=
  ∑ i, p i * exp (u * (-log (p i) - entropy p))

/-- An all-real concentration estimate on information. -/
def Concentrated (p : ι → ℝ) (V : ℝ) : Prop :=
  ∀ u : ℝ, moment p u ≤ exp (V * u ^ 2)

private theorem log_tilt {b p : ℝ} (hb : 0 ≤ b) (hp : 0 < p) (a : ℝ) :
    b * (a - (log b - log p)) ≤ p * exp a - b := by
  rcases hb.eq_or_lt with rfl | h
  · simpa using (mul_pos hp (exp_pos a)).le
  have hl := log_le_sub_one_of_pos (div_pos (mul_pos hp (exp_pos a)) h)
  rw [log_div (mul_pos hp (exp_pos a)).ne' h.ne', log_mul hp.ne' (exp_pos a).ne',
    log_exp] at hl
  have ht := mul_le_mul_of_nonneg_left hl h.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ne', mul_one] at ht
  linarith

variable {b p : ι → ℝ} {V : ℝ}

/-- The finite entropy variational inequality, with zeros allowed in the tilted law. -/
theorem information_tilt (hp : ∀ i, 0 < p i) (hb : ∀ i, 0 ≤ b i)
    (hs : ∑ i, b i = 1) (hc : Concentrated p V) (u : ℝ) :
    u * (entropy b - entropy p + cost b p) ≤ cost b p + V * u ^ 2 := by
  let a (i : ι) := u * (-log (p i) - entropy p) - V * u ^ 2
  have hupper : ∑ i, p i * exp (a i) ≤ 1 := by
    calc
      _ = moment p u / exp (V * u ^ 2) := by
        rw [moment, div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by dsimp [a]; rw [exp_sub, div_eq_mul_inv, mul_assoc]
      _ ≤ 1 := (div_le_one (exp_pos _)).mpr (hc u)
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => log_tilt (hb i) (hp i) (a i))
  rw [Finset.sum_sub_distrib, hs] at h
  have he : ∑ i, b i * (a i - (log (b i) - log (p i))) =
      u * (entropy b - entropy p + cost b p) - V * u ^ 2 - cost b p := by
    calc
      _ = ∑ i, (u * (-b i * log (b i) - b i * entropy p +
          b i * (log (b i) - log (p i))) - b i * (V * u ^ 2) -
            b i * (log (b i) - log (p i))) := by
              apply Finset.sum_congr rfl
              intro i _
              dsimp [a]
              ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
          neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul, hs, one_mul]
        rfl
  rw [he] at h
  linarith

/-- Optimize the tilt, including zero cost, without dividing by the cost. -/
theorem transport_square (hp : ∀ i, 0 < p i) (hb : ∀ i, 0 ≤ b i)
    (hs : ∑ i, b i = 1) (hc : Concentrated p V) (hV : 0 < V) :
    (entropy b - entropy p + cost b p) ^ 2 ≤ 4 * V * cost b p := by
  have h := information_tilt hp hb hs hc ((entropy b - entropy p + cost b p) / (2 * V))
  field_simp at h
  linarith

theorem transport (hp : ∀ i, 0 < p i) (hb : ∀ i, 0 ≤ b i)
    (hs : ∑ i, b i = 1) (hc : Concentrated p V) (hV : 0 < V) :
    0 ≤ cost b p ∧ |entropy b - entropy p + cost b p| ≤ 2 * √(V * cost b p) := by
  have hx := information_tilt hp hb hs hc 0
  simp at hx
  refine ⟨hx, ?_⟩
  have hsqrt := Real.sq_sqrt (mul_nonneg hV.le hx)
  have ht := transport_square hp hb hs hc hV
  have htwo : 0 ≤ 2 * √(V * cost b p) := mul_nonneg (by norm_num) (sqrt_nonneg _)
  apply le_of_sq_le_sq _ htwo
  rw [sq_abs, mul_pow, hsqrt]
  linarith

end SmoothImages
