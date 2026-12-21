import EntropyIncrements.Heat.Moments

/-!
# Differentiating moments along a generating component

We hold the realized noise fixed as the signal is scaled. Writing each
unnormalized moment as a finite sum gives one differentiation rule for all
orders. Its first two instances suffice for both derivatives of the
Fisher curve.
-/

noncomputable section

open MeasureTheory Real Finset

namespace EntropyIncrements.Gauss.Moving

variable {Ω : Type*} [Fintype Ω]

/-- Posterior moment on the path of a fixed generating label and noise. -/
def along (w Y : Ω → ℝ) (k : ℕ) (i : Ω) (t g : ℝ) : ℝ :=
  posteriorPower w Y k t (g + exp t * Y i)

private def numerator (w Y : Ω → ℝ) (k : ℕ) (i : Ω) (t g : ℝ) : ℝ :=
  ∑ j, w j * bell (g + exp t * Y i - exp t * Y j) *
    (exp t * Y j - (g + exp t * Y i))^k

private theorem term_derivative (a b p g t : ℝ) (k : ℕ) :
    HasDerivAt (fun r => p * bell (g + exp r * a - exp r * b) *
      (exp r * b - (g + exp r * a))^k)
      (let z := exp t * b - (g + exp t * a)
       let m := p * bell (g + exp t * a - exp t * b)
       (k : ℝ) * (m * z^k + g * (m * z^(k-1))) - m * z^(k+2) - g * (m * z^(k+1))) t := by
  have hx := ((hasDerivAt_const t g).add ((Real.hasDerivAt_exp t).mul_const a)).sub
    ((Real.hasDerivAt_exp t).mul_const b)
  have hz := ((Real.hasDerivAt_exp t).mul_const b).sub
    ((hasDerivAt_const t g).add ((Real.hasDerivAt_exp t).mul_const a))
  have h := ((((hx.fun_pow 2).neg.div_const 2).exp).const_mul p).mul (hz.fun_pow k)
  unfold bell
  convert h using 1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  cases k <;> simp only [Nat.succ_sub_one, pow_succ, pow_zero, Nat.cast_zero, Nat.cast_succ] <;> ring

variable (w Y : Ω → ℝ)

private theorem numerator_derivative (k : ℕ) (i : Ω) (t g : ℝ) :
    HasDerivAt (fun r => numerator w Y k i r g)
      ((k : ℝ) * (numerator w Y k i t g + g * numerator w Y (k-1) i t g) -
        numerator w Y (k+2) i t g - g * numerator w Y (k+1) i t g) t := by
  unfold numerator
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact HasDerivAt.fun_sum (u := univ) fun j _ => term_derivative (Y i) (Y j) (w j) g t k

theorem along_one (i : Ω) (t g : ℝ) : along w Y 1 i t g = sample w Y t i g :=
  posteriorPower_one w Y t _

theorem along_two (i : Ω) (t g : ℝ) :
    along w Y 2 i t g = posteriorSq w Y t (g + exp t * Y i) := rfl

variable (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
include hw hw1

theorem along_continuous (k : ℕ) (i : Ω) (t : ℝ) : Continuous (along w Y k i t) := by
  have h := (posteriorPower_continuous w Y hw hw1 k).comp
    (show Continuous (fun g : ℝ => (t, g + exp t * Y i)) by fun_prop)
  simpa only [Function.comp_def, along] using h

theorem along_continuous_time (k : ℕ) (i : Ω) (g : ℝ) :
    Continuous (fun t => along w Y k i t g) := by
  have h := (posteriorPower_continuous w Y hw hw1 k).comp
    (show Continuous (fun t : ℝ => (t, g + exp t * Y i)) by fun_prop)
  simpa only [Function.comp_def, along] using h

theorem along_zero (i : Ω) (t g : ℝ) : along w Y 0 i t g = 1 :=
  posteriorPower_zero w Y hw hw1 t _

private theorem numerator_eq (k : ℕ) (i : Ω) (t g : ℝ) :
    numerator w Y k i t g = along w Y k i t g * mix w Y t (g + exp t * Y i) :=
  (posteriorPower_mul_mix w Y hw hw1 k t _).symm

theorem along_derivative (k : ℕ) (i : Ω) (t g : ℝ) :
    HasDerivAt (fun r => along w Y k i r g)
      ((k : ℝ) * (along w Y k i t g + g * along w Y (k-1) i t g) -
        along w Y (k+2) i t g - g * along w Y (k+1) i t g +
        along w Y k i t g * (along w Y 2 i t g + g * along w Y 1 i t g)) t := by
  have hn := numerator_derivative w Y k i t g
  have hd : HasDerivAt (fun r => mix w Y r (g + exp r * Y i))
      (-(numerator w Y 2 i t g) - g * numerator w Y 1 i t g) t := by
    have hz := numerator_derivative w Y 0 i t g
    simp only [Nat.cast_zero, zero_mul, zero_sub, Nat.zero_add] at hz
    have hm (r : ℝ) : numerator w Y 0 i r g = mix w Y r (g + exp r * Y i) := by
      simp only [numerator, pow_zero, mul_one, mix]
    simpa only [hm] using hz
  have hp := (mix_pos w Y hw hw1 t (g + exp t * Y i)).ne'
  convert hn.div hd hp using 1
  rw [eq_div_iff (pow_ne_zero 2 hp)]
  simp only [numerator_eq w Y hw hw1]
  ring

/-- Derivatives of the first two moments, in terms of the first four. -/
def scoreRate (s q r g : ℝ) : ℝ :=
  s + g - r - g * q + s * (q + g * s)

def squareRate (s q r d g : ℝ) : ℝ :=
  2 * (q + g * s) - d - g * r + q * (q + g * s)

/-- Its expectation is the Fisher information by orthogonal projection. -/
def objective (w Y : Ω → ℝ) (i : Ω) (t g : ℝ) : ℝ :=
  -2 * (g * sample w Y t i g) - sample w Y t i g ^ 2

/-- Differentiate before conditioning on the observation. -/
def direct (w Y : Ω → ℝ) (i : Ω) (t g : ℝ) : ℝ :=
  -2 * (g + sample w Y t i g) *
    scoreRate (sample w Y t i g) (along w Y 2 i t g) (along w Y 3 i t g) g

/-- Conditional mean of the direct derivative. -/
def projected (w Y : Ω → ℝ) (i : Ω) (t g : ℝ) : ℝ :=
  let v := along w Y 2 i t g - sample w Y t i g ^ 2
  2 * (v^2 - v)

/-- Differentiate the projected formula along the same generating label. -/
def acceleration (w Y : Ω → ℝ) (i : Ω) (t g : ℝ) : ℝ :=
  let s := sample w Y t i g
  let q := along w Y 2 i t g
  let r := along w Y 3 i t g
  let d := along w Y 4 i t g
  2 * (2 * (q - s^2) - 1) * (squareRate s q r d g - 2 * s * scoreRate s q r g)

theorem sample_derivative (i : Ω) (t g : ℝ) :
    HasDerivAt (fun r => sample w Y r i g)
      (scoreRate (sample w Y t i g) (along w Y 2 i t g) (along w Y 3 i t g) g) t := by
  have h := along_derivative w Y hw hw1 1 i t g
  norm_num [along_one, along_zero w Y hw hw1] at h
  exact h

theorem square_derivative (i : Ω) (t g : ℝ) :
    HasDerivAt (fun r => along w Y 2 i r g)
      (squareRate (sample w Y t i g) (along w Y 2 i t g)
        (along w Y 3 i t g) (along w Y 4 i t g) g) t := by
  have h := along_derivative w Y hw hw1 2 i t g
  norm_num [along_one] at h
  exact h

theorem objective_derivative (i : Ω) (t g : ℝ) :
    HasDerivAt (fun r => objective w Y i r g) (direct w Y i t g) t := by
  have hs := sample_derivative w Y hw hw1 i t g
  convert ((hs.const_mul g).const_mul (-2)).sub (hs.fun_pow 2) using 1
  unfold direct
  ring

theorem projected_derivative (i : Ω) (t g : ℝ) :
    HasDerivAt (fun r => projected w Y i r g) (acceleration w Y i t g) t := by
  have hs := sample_derivative w Y hw hw1 i t g
  have hq := square_derivative w Y hw hw1 i t g
  have hv := hq.sub (hs.fun_pow 2)
  convert ((hv.fun_pow 2).sub hv).const_mul 2 using 1
  simp only [acceleration, Pi.sub_apply]
  ring

theorem objective_continuous (i : Ω) (t : ℝ) : Continuous (objective w Y i t) := by
  have hs := sample_continuous w Y hw hw1 t i
  unfold objective
  fun_prop

theorem direct_continuous (i : Ω) (t : ℝ) : Continuous (direct w Y i t) := by
  have hs := sample_continuous w Y hw hw1 t i
  have hq := along_continuous w Y hw hw1 2 i t
  have hr := along_continuous w Y hw hw1 3 i t
  unfold direct scoreRate
  fun_prop

theorem projected_continuous (i : Ω) (t : ℝ) : Continuous (projected w Y i t) := by
  have hs := sample_continuous w Y hw hw1 t i
  have hq := along_continuous w Y hw hw1 2 i t
  unfold projected
  fun_prop

theorem projected_continuous_time (i : Ω) (g : ℝ) :
    Continuous (fun t => projected w Y i t g) := by
  have hs := sample_continuous_time w Y hw hw1 i g
  have hq := along_continuous_time w Y hw hw1 2 i g
  unfold projected
  fun_prop

theorem acceleration_continuous (i : Ω) (t : ℝ) :
    Continuous (acceleration w Y i t) := by
  have hs := sample_continuous w Y hw hw1 t i
  have hq := along_continuous w Y hw hw1 2 i t
  have hr := along_continuous w Y hw hw1 3 i t
  have hd := along_continuous w Y hw hw1 4 i t
  unfold acceleration squareRate scoreRate
  fun_prop

end EntropyIncrements.Gauss.Moving
