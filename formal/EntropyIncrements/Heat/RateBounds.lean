import EntropyIncrements.Heat.MomentRates
import EntropyIncrements.Heat.FisherBound

/-!
# Uniform domination of the differentiated integrands

Write s, q, r, d for the first four posterior moments of the negative
noise. We measure their size against R with R² = 1 + g⁴ + d. The direct
and projected first derivatives and the differentiated projection are
all bounded by 120 R⁴. Two applications of the posterior square inequality
then leave only the eighth moments that appear in the common budget.
-/

noncomputable section

open Real Finset

namespace EntropyIncrements.Gauss.Moving

private structure Bounds (R s q r d g : ℝ) : Prop where
  one : 1 ≤ R
  score : |s| ≤ R
  noise : |g| ≤ R
  square : |q| ≤ R
  third : |r| ≤ R^2
  fourth : |d| ≤ R^2
  cross : |q + g * s| ≤ 2 * R
  variance : |q - s^2| ≤ R

namespace Bounds

variable {R s q r d g : ℝ} (h : Bounds R s q r d g)
include h

private theorem score_rate : |scoreRate s q r g| ≤ 6 * R^2 := by
  have hn : 0 ≤ R := zero_le_one.trans h.one
  have hgq : |g * q| ≤ R * R := by
    rw [abs_mul]
    exact mul_le_mul h.noise h.square (abs_nonneg _) hn
  have hsc : |s * (q + g * s)| ≤ R * (2 * R) := by
    rw [abs_mul]
    exact mul_le_mul h.score h.cross (abs_nonneg _) hn
  unfold scoreRate
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h.score, abs_le.mp h.noise, abs_le.mp h.third,
    abs_le.mp hgq, abs_le.mp hsc, pow_le_pow_right₀ h.one (by decide : 1 ≤ 2)]

private theorem square_rate : |squareRate s q r d g| ≤ 8 * R^3 := by
  have hn : 0 ≤ R := zero_le_one.trans h.one
  have hgr : |g * r| ≤ R * R^2 := by
    rw [abs_mul]
    exact mul_le_mul h.noise h.third (abs_nonneg _) hn
  have hqc : |q * (q + g * s)| ≤ R * (2 * R) := by
    rw [abs_mul]
    exact mul_le_mul h.square h.cross (abs_nonneg _) hn
  unfold squareRate
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h.cross, abs_le.mp h.fourth, abs_le.mp hgr,
    abs_le.mp hqc, pow_le_pow_right₀ h.one (by decide : 1 ≤ 3),
    pow_le_pow_right₀ h.one (by decide : 2 ≤ 3)]

private theorem direct_le :
    |-2 * (g + s) * scoreRate s q r g| ≤ 120 * R^4 := by
  have hl : |-2 * (g + s)| ≤ 4 * R := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h.noise, abs_le.mp h.score]
  rw [abs_mul]
  refine (mul_le_mul hl h.score_rate (abs_nonneg _) (by linarith [h.one])).trans ?_
  linarith only [pow_le_pow_right₀ h.one (by decide : 3 ≤ 4), pow_nonneg (zero_le_one.trans h.one) 3]

private theorem projected_le : |2 * ((q - s^2)^2 - (q - s^2))| ≤ 120 * R^4 := by
  have hv := sq_le_sq.mpr (h.variance.trans (le_abs_self R))
  rw [abs_le]
  constructor <;> linarith only [hv, abs_le.mp h.variance, sq_nonneg (q - s^2), sq_nonneg R,
    pow_le_pow_right₀ h.one (by decide : 1 ≤ 2), pow_le_pow_right₀ h.one (by decide : 2 ≤ 4)]

private theorem acceleration_le :
    |2 * (2 * (q - s^2) - 1) * (squareRate s q r d g - 2 * s * scoreRate s q r g)| ≤
      120 * R^4 := by
  have hn : 0 ≤ R := zero_le_one.trans h.one
  have hl : |2 * (2 * (q - s^2) - 1)| ≤ 6 * R := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h.variance, h.one]
  have hs : |2 * s| ≤ 2 * R := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left h.score (by norm_num)
  have hm : |2 * s * scoreRate s q r g| ≤ 2 * R * (6 * R^2) := by
    rw [abs_mul]
    exact mul_le_mul hs h.score_rate (abs_nonneg _) (by positivity)
  have hr : |squareRate s q r d g - 2 * s * scoreRate s q r g| ≤ 20 * R^3 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h.square_rate, abs_le.mp hm]
  rw [abs_mul]
  refine (mul_le_mul hl hr (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end Bounds

private theorem bounds_of_moments {s q r d g : ℝ}
    (hs : s^2 ≤ q) (hq : q^2 ≤ d) (hr : |r| ≤ 1 + d) :
    Bounds (√(1 + g^4 + d)) s q r d g := by
  let R := √(1 + g^4 + d)
  have hd := (sq_nonneg q).trans hq
  have hR : R^2 = 1 + g^4 + d := Real.sq_sqrt (by positivity)
  have h1 : 1 ≤ R := one_le_sqrt.mpr (by linarith only [hd, pow_nonneg (sq_nonneg g) 2])
  have hR2 : R ≤ R^2 := by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 2)
  have h2 : |q| ≤ R := Real.abs_le_sqrt (by linarith only [hq, pow_nonneg (sq_nonneg g) 2])
  have hg : g^2 ≤ R := Real.le_sqrt_of_sq_le (by linarith only [hd])
  have hs' : s^2 ≤ R := hs.trans ((le_abs_self _).trans h2)
  refine ⟨h1, abs_le_of_sq_le_sq (hs'.trans hR2) (zero_le_one.trans h1),
    abs_le_of_sq_le_sq (hg.trans hR2) (zero_le_one.trans h1), h2, ?_, ?_, ?_, ?_⟩
  · change |r| ≤ R^2
    linarith only [hr, hR, pow_nonneg (sq_nonneg g) 2]
  · change |d| ≤ R^2
    rw [abs_of_nonneg hd]
    linarith only [hR, pow_nonneg (sq_nonneg g) 2]
  · change |q + g * s| ≤ 2 * R
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h2, hs', hg, sq_nonneg (g - s), sq_nonneg (g + s)]
  · change |q - s^2| ≤ R
    rw [abs_of_nonneg (sub_nonneg.mpr hs)]
    linarith only [abs_le.mp h2, sq_nonneg s]

private theorem radius_fourth {d e g : ℝ} (hd : 0 ≤ d) (he : d^2 ≤ e) :
    120 * (√(1 + g^4 + d))^4 ≤ 360 * ((1 + g^8) + e) := by
  have h : (√(1 + g^4 + d))^4 = (1 + g^4 + d)^2 := by
    calc
      _ = ((√(1 + g^4 + d))^2)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]
  rw [h]
  linarith only [he, sq_nonneg (1 - g^4), sq_nonneg (1 - d), sq_nonneg (g^4 - d)]

variable {Ω : Type*} [Fintype Ω]
variable (w Y : Ω → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
include hw hw1

private theorem channel_bounds (i : Ω) (t g : ℝ) :
    Bounds (√(1 + g^4 + along w Y 4 i t g)) (sample w Y t i g)
      (along w Y 2 i t g) (along w Y 3 i t g) (along w Y 4 i t g) g :=
  bounds_of_moments (score_sq_le_posteriorSq w Y hw hw1 t (g + exp t * Y i))
    (posteriorPower_sq_le w Y hw hw1 2 t _) (posteriorThird_bound w Y hw hw1 t _)

private theorem channel_radius (i : Ω) (t g : ℝ) :
    120 * (√(1 + g^4 + along w Y 4 i t g))^4 ≤ budget w Y i t g :=
  radius_fourth ((sq_nonneg _).trans (posteriorPower_sq_le w Y hw hw1 2 t (g + exp t * Y i)))
    (posteriorPower_sq_le w Y hw hw1 4 t _)

theorem direct_bound (i : Ω) (t g : ℝ) :
    |direct w Y i t g| ≤ budget w Y i t g :=
  (channel_bounds w Y hw hw1 i t g).direct_le.trans (channel_radius w Y hw hw1 i t g)

theorem projected_bound (i : Ω) (t g : ℝ) :
    |projected w Y i t g| ≤ budget w Y i t g :=
  (channel_bounds w Y hw hw1 i t g).projected_le.trans (channel_radius w Y hw hw1 i t g)

theorem acceleration_bound (i : Ω) (t g : ℝ) :
    |acceleration w Y i t g| ≤ budget w Y i t g :=
  (channel_bounds w Y hw hw1 i t g).acceleration_le.trans (channel_radius w Y hw hw1 i t g)

end EntropyIncrements.Gauss.Moving
