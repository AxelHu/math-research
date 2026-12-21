import EntropyIncrements.Heat.Curve

/-!
# Posterior moments for the finite Gaussian channel

The powers below are powers of the negative noise, so the first moment
is the observed score. We use eighth moments twice. Conditioning on a
generating label gives an integrable envelope for all times. Averaging
back over the labels gives a bound independent even of the alphabet.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped Topology NNReal

namespace EntropyIncrements.Gauss

variable {Ω : Type*} [Fintype Ω]

/-- Conditional moment of the negative noise at the observed value. -/
def posteriorPower (w Y : Ω → ℝ) (k : ℕ) (t x : ℝ) : ℝ :=
  (∑ j, w j * bell (x - exp t * Y j) * (exp t * Y j - x)^k) / mix w Y t x

/-- Variance of the noise conditional on the observation. -/
def posteriorVar (w Y : Ω → ℝ) (t x : ℝ) : ℝ :=
  posteriorSq w Y t x - score w Y t x ^ 2

theorem std_eighth_integrable : Integrable (fun g : ℝ => g ^ 8) std := by
  have h : MemLp (fun g : ℝ => g) (↑(8 : ℕ)) std :=
    memLp_id_gaussianReal' _ (by simp)
  simpa only [Real.norm_eq_abs, Even.pow_abs (by decide : Even 8)] using
    h.integrable_norm_pow'

private theorem bell_eighth_le (z g : ℝ) :
    z^8 * bell z ≤ 16 * g^8 * bell z + 16^4 * bell g := by
  rcases le_or_gt (z^2) (2 * g^2) with h | h
  · have hpow : z^8 ≤ 16 * g^8 := by
      convert pow_le_pow_left₀ (sq_nonneg z) h 4 using 1 <;> ring
    exact (mul_le_mul_of_nonneg_right hpow (bell_pos z).le).trans
      (le_add_of_nonneg_right (by have := bell_pos g; positivity))
  · have hz : z^2 ≤ 16 * exp ((z^2 - g^2) / 8) := by
      linarith only [h, add_one_le_exp ((z^2 - g^2) / 8)]
    have hpow : z^8 ≤ 16^4 * exp ((z^2 - g^2) / 2) := by
      have h4 := pow_le_pow_left₀ (sq_nonneg z) hz 4
      rw [mul_pow, ← Real.exp_nat_mul] at h4
      convert h4 using 1
      · ring
      · norm_num
        ring
    have hexp : exp ((z^2 - g^2) / 2) * bell z = bell g := by
      unfold bell
      rw [← Real.exp_add]
      congr 1
      ring
    refine (mul_le_mul_of_nonneg_right hpow (bell_pos z).le).trans ?_
    rw [mul_assoc, hexp]
    exact le_add_of_nonneg_left (by have := bell_pos z; positivity)

variable (w Y : Ω → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)

theorem posteriorPower_one (t x : ℝ) : posteriorPower w Y 1 t x = score w Y t x := by
  simp only [posteriorPower, pow_one, score]

theorem posteriorPower_two (t x : ℝ) : posteriorPower w Y 2 t x = posteriorSq w Y t x := rfl

include hw hw1

theorem posteriorPower_zero (t x : ℝ) : posteriorPower w Y 0 t x = 1 := by
  simp only [posteriorPower, pow_zero, mul_one]
  exact div_self (mix_pos w Y hw hw1 t x).ne'

theorem posteriorPower_mul_mix (k : ℕ) (t x : ℝ) :
    posteriorPower w Y k t x * mix w Y t x =
      ∑ j, w j * bell (x - exp t * Y j) * (exp t * Y j - x)^k :=
  div_mul_cancel₀ _ (mix_pos w Y hw hw1 t x).ne'

theorem posteriorPower_continuous (k : ℕ) :
    Continuous (fun p : ℝ × ℝ => posteriorPower w Y k p.1 p.2) := by
  unfold posteriorPower
  refine Continuous.div ?_ (mix_continuous w Y) (fun p => (mix_pos w Y hw hw1 p.1 p.2).ne')
  unfold bell
  fun_prop

theorem posteriorVar_nonneg (t x : ℝ) : 0 ≤ posteriorVar w Y t x :=
  sub_nonneg.mpr (score_sq_le_posteriorSq w Y hw hw1 t x)

/-- Jensen's inequality for a square in a single posterior distribution. -/
theorem posteriorPower_sq_le (k : ℕ) (t x : ℝ) :
    posteriorPower w Y k t x ^ 2 ≤ posteriorPower w Y (k * 2) t x := by
  let a := posteriorPower w Y k t x
  have hvar : 0 ≤ ∑ j, w j * bell (x - exp t * Y j) * ((exp t * Y j - x)^k - a)^2 :=
    sum_nonneg fun j _ => mul_nonneg (mul_pos (hw j) (bell_pos _)).le (sq_nonneg _)
  have hcalc :
      (∑ j, w j * bell (x - exp t * Y j) * ((exp t * Y j - x)^k - a)^2) =
      posteriorPower w Y (k * 2) t x * mix w Y t x -
        2 * a * (posteriorPower w Y k t x * mix w Y t x) + a^2 * mix w Y t x := by
    rw [posteriorPower_mul_mix w Y hw hw1, posteriorPower_mul_mix w Y hw hw1]
    unfold mix
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, pow_mul]
    exact sum_congr rfl fun j _ => by ring
  rw [hcalc] at hvar
  apply le_of_mul_le_mul_right _ (mix_pos w Y hw hw1 t x)
  dsimp [a] at hvar
  linarith only [hvar]

theorem posteriorThird_bound (t x : ℝ) :
    |posteriorPower w Y 3 t x| ≤ 1 + posteriorPower w Y 4 t x := by
  apply le_of_mul_le_mul_right _ (mix_pos w Y hw hw1 t x)
  conv_lhs =>
    rhs
    rw [← abs_of_pos (mix_pos w Y hw hw1 t x)]
  rw [← abs_mul, posteriorPower_mul_mix w Y hw hw1,
    add_mul, one_mul, posteriorPower_mul_mix w Y hw hw1]
  unfold mix
  rw [← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  let z := exp t * Y j - x
  have hz : |z^3| ≤ 1 + z^4 := by
    rw [abs_le]
    constructor
    · nlinarith only [sq_nonneg (z^2 + z), sq_nonneg (z^2 - 1), sq_nonneg z]
    · nlinarith only [sq_nonneg (z^2 - z), sq_nonneg (z^2 - 1), sq_nonneg z]
  rw [abs_mul, abs_of_pos (mul_pos (hw j) (bell_pos _))]
  simpa only [mul_add, mul_one] using
    mul_le_mul_of_nonneg_left hz (mul_pos (hw j) (bell_pos (x - exp t * Y j))).le

theorem posteriorEighth_nonneg (t x : ℝ) : 0 ≤ posteriorPower w Y 8 t x :=
  (sq_nonneg _).trans (posteriorPower_sq_le w Y hw hw1 4 t x)

/-- This bound depends on the generating label, but is uniform in time. -/
theorem posteriorEighth_le (t : ℝ) (i : Ω) (g : ℝ) :
    posteriorPower w Y 8 t (g + exp t * Y i) ≤ 16 * g^8 + 16^4 / w i := by
  let x := g + exp t * Y i
  have hm : 16^4 * bell g ≤ 16^4 / w i * mix w Y t x := by
    have h := mul_le_mul_of_nonneg_left (component_le_mix w Y hw t i g)
      (div_nonneg (by norm_num : (0:ℝ) ≤ 16^4) (hw i).le)
    rw [← mul_assoc, div_mul_cancel₀ _ (hw i).ne'] at h
    exact h
  change posteriorPower w Y 8 t x ≤ _
  apply le_of_mul_le_mul_right _ (mix_pos w Y hw hw1 t x)
  rw [posteriorPower_mul_mix w Y hw hw1, add_mul]
  refine le_trans ?_ (add_le_add (le_refl _) hm)
  have htotal : 16^4 * bell g = ∑ j, w j * (16^4 * bell g) := by
    rw [← sum_mul, hw1, one_mul]
  rw [htotal]
  unfold mix
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have h := mul_le_mul_of_nonneg_left (bell_eighth_le (x - exp t * Y j) g) (hw j).le
  rw [show exp t * Y j - x = -(x - exp t * Y j) by ring, Even.neg_pow (by decide : Even 8)]
  linarith only [h]

theorem posteriorEighth_integrable (t : ℝ) (i : Ω) :
    Integrable (fun g => posteriorPower w Y 8 t (g + exp t * Y i)) std := by
  have h := (posteriorPower_continuous w Y hw hw1 8).comp
    (show Continuous (fun g : ℝ => (t, g + exp t * Y i)) by fun_prop)
  refine ((std_eighth_integrable.const_mul 16).add (integrable_const (16^4 / w i))).mono'
    h.aestronglyMeasurable ?_
  filter_upwards with g
  rw [Real.norm_of_nonneg (posteriorEighth_nonneg w Y hw hw1 t _)]
  exact posteriorEighth_le w Y hw hw1 t i g

/-- The unconditional moment is independent of the signal and its weights. -/
theorem posteriorEighth_mean (t : ℝ) :
    (∑ i, w i * ∫ g, posteriorPower w Y 8 t (g + exp t * Y i) ∂std) =
      ∫ g : ℝ, g^8 ∂std := by
  let u : Ω → ℝ := fun i => exp t * Y i
  have ha := integral_observation w u (fun i g => posteriorPower w Y 8 t (g + exp t * Y i))
    (posteriorEighth_integrable w Y hw hw1 t)
  have hb := integral_observation w u (fun _ g => g^8) (fun _ => std_eighth_integrable)
  rw [ha]
  rw [← sum_mul, hw1, one_mul] at hb
  rw [hb]
  apply integral_congr_ae
  filter_upwards with x
  simp only [u, sub_add_cancel]
  congr 1
  rw [← sum_mul, ← mul_comm (posteriorPower w Y 8 t x)]
  change posteriorPower w Y 8 t x * mix w Y t x = _
  rw [posteriorPower_mul_mix w Y hw hw1]
  exact sum_congr rfl fun i _ => by ring

end EntropyIncrements.Gauss
