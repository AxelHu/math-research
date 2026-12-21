import EntropyIncrements.GaussBase

/-!
# Uniform envelopes for a finite Gaussian observation

We condition on the label which generated the observation only when choosing
the envelope. The other labels may be arbitrarily far away. The estimate
for the posterior second moment is independent of time and of the signal.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset

namespace EntropyIncrements.Gauss

theorem bell_pos (x : ℝ) : 0 < bell x := exp_pos _

theorem bell_le_one (x : ℝ) : bell x ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])

theorem bell_continuous : Continuous bell := by
  unfold bell
  fun_prop

/-- The cost of a residual above the realized squared noise is uniformly bounded. -/
theorem bell_sq_diff_le (z g : ℝ) : (z^2 - g^2) * bell z ≤ 2 * bell g := by
  have he : (z^2 - g^2) / 2 ≤ exp ((z^2 - g^2) / 2) :=
    le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
  have hh : exp ((z^2 - g^2) / 2) * bell z = bell g := by
    unfold bell
    rw [← Real.exp_add]
    congr 1
    ring
  nlinarith only [mul_le_mul_of_nonneg_right he (bell_pos z).le, hh]

variable {Ω : Type*} [Fintype Ω]

/-- A probability vector has a nonempty index type, without a separate typeclass input. -/
theorem alphabet_nonempty (w : Ω → ℝ) (hw1 : ∑ i, w i = 1) : Nonempty Ω := by
  apply not_isEmpty_iff.mp
  intro h
  letI := h
  simp at hw1

/-- The posterior mean of the squared noise, at a fixed observed value. -/
def posteriorSq (w Y : Ω → ℝ) (t x : ℝ) : ℝ :=
  (∑ j, w j * bell (x - exp t * Y j) * (exp t * Y j - x)^2) / mix w Y t x

/-- Log information ratio on the component indexed by i. -/
def info (w Y : Ω → ℝ) (i : Ω) (t g : ℝ) : ℝ :=
  log (bell g / mix w Y t (g + exp t * Y i))

/-- The time derivative of the information ratio in logarithmic coordinates. -/
def infoRate (w Y : Ω → ℝ) (i : Ω) (t g : ℝ) : ℝ :=
  posteriorSq w Y t (g + exp t * Y i) + g * sample w Y t i g

variable (w Y : Ω → ℝ)

theorem mix_continuous : Continuous (fun p : ℝ × ℝ => mix w Y p.1 p.2) := by
  unfold mix bell
  fun_prop

variable (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)

include hw hw1

theorem mix_pos (t x : ℝ) : 0 < mix w Y t x := by
  letI := alphabet_nonempty w hw1
  exact Finset.sum_pos (fun i _ => mul_pos (hw i) (bell_pos _)) univ_nonempty

theorem mix_le_one (t x : ℝ) : mix w Y t x ≤ 1 := by
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hw1.le
  exact mul_le_of_le_one_right (hw i).le (bell_le_one _)

theorem score_joint_continuous :
    Continuous (fun p : ℝ × ℝ => score w Y p.1 p.2) := by
  unfold score
  refine Continuous.div ?_ (mix_continuous w Y) (fun p => (mix_pos w Y hw hw1 p.1 p.2).ne')
  unfold bell
  fun_prop

theorem score_continuous (t : ℝ) : Continuous (score w Y t) := by
  have h := (score_joint_continuous w Y hw hw1).comp
    (show Continuous (fun x : ℝ => (t,x)) by fun_prop)
  simpa only [Function.comp_def] using h

theorem sample_continuous (t : ℝ) (i : Ω) : Continuous (sample w Y t i) := by
  have h := (score_continuous w Y hw hw1 t).comp
    (show Continuous (fun g : ℝ => g + exp t * Y i) by fun_prop)
  simpa only [Function.comp_def, sample] using h

theorem sample_continuous_time (i : Ω) (g : ℝ) :
    Continuous (fun t => sample w Y t i g) := by
  have h := (score_joint_continuous w Y hw hw1).comp
    (show Continuous (fun t : ℝ => (t, g + exp t * Y i)) by fun_prop)
  simpa only [Function.comp_def, sample] using h

theorem posteriorSq_continuous (t : ℝ) : Continuous (posteriorSq w Y t) := by
  unfold posteriorSq
  have h : Continuous (mix w Y t) := by
    unfold mix bell
    fun_prop
  refine Continuous.div ?_ h (fun x => (mix_pos w Y hw hw1 t x).ne')
  unfold bell
  fun_prop

theorem info_continuous (i : Ω) (t : ℝ) : Continuous (info w Y i t) := by
  have hm : Continuous (fun g => mix w Y t (g + exp t * Y i)) := by
    unfold mix bell
    fun_prop
  have hp := fun g => (mix_pos w Y hw hw1 t (g + exp t * Y i)).ne'
  exact (bell_continuous.div hm hp).log (fun g => div_ne_zero (bell_pos g).ne' (hp g))

theorem infoRate_continuous (i : Ω) (t : ℝ) : Continuous (infoRate w Y i t) := by
  exact ((posteriorSq_continuous w Y hw hw1 t).comp
    (show Continuous (fun g : ℝ => g + exp t * Y i) by fun_prop)).add
      ((show Continuous (fun g : ℝ => g) by fun_prop).mul (sample_continuous w Y hw hw1 t i))

theorem score_mul_mix (t x : ℝ) :
    score w Y t x * mix w Y t x =
      ∑ j, w j * bell (x - exp t * Y j) * (exp t * Y j - x) :=
  div_mul_cancel₀ _ (mix_pos w Y hw hw1 t x).ne'

theorem posteriorSq_mul_mix (t x : ℝ) :
    posteriorSq w Y t x * mix w Y t x =
      ∑ j, w j * bell (x - exp t * Y j) * (exp t * Y j - x)^2 :=
  div_mul_cancel₀ _ (mix_pos w Y hw hw1 t x).ne'

theorem score_sq_le_posteriorSq (t x : ℝ) :
    score w Y t x ^ 2 ≤ posteriorSq w Y t x := by
  let a := score w Y t x
  have hvar : 0 ≤ ∑ j, w j * bell (x - exp t * Y j) * (exp t * Y j - x - a)^2 :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_pos (hw j) (bell_pos _)).le (sq_nonneg _)
  have hcalc :
      (∑ j, w j * bell (x - exp t * Y j) * (exp t * Y j - x - a)^2) =
      posteriorSq w Y t x * mix w Y t x -
        2 * a * (score w Y t x * mix w Y t x) + a^2 * mix w Y t x := by
    rw [score_mul_mix w Y hw hw1, posteriorSq_mul_mix w Y hw hw1]
    unfold mix
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hcalc] at hvar
  apply le_of_mul_le_mul_right _ (mix_pos w Y hw hw1 t x)
  dsimp [a] at hvar
  linarith only [hvar]

omit hw1 in
theorem component_le_mix (t : ℝ) (i : Ω) (g : ℝ) :
    w i * bell g ≤ mix w Y t (g + exp t * Y i) := by
  unfold mix
  have h := Finset.single_le_sum
    (f := fun j => w j * bell (g + exp t * Y i - exp t * Y j))
    (fun j _ => (mul_pos (hw j) (bell_pos _)).le) (Finset.mem_univ i)
  simpa only [add_sub_cancel_right] using h

omit hw1 in
theorem atom_pos (i : Ω) : 0 < atom w Y i := by
  let f := fun j => if Y j = Y i then w j else 0
  have hf : ∀ j ∈ univ, 0 ≤ f j := fun j _ => by
    unfold f
    split
    · exact (hw j).le
    · exact le_rfl
  exact lt_of_lt_of_le (by simpa [f] using hw i) (Finset.single_le_sum hf (mem_univ i))

theorem posteriorSq_le (t : ℝ) (i : Ω) (g : ℝ) :
    posteriorSq w Y t (g + exp t * Y i) ≤ g^2 + 2 / w i := by
  let x := g + exp t * Y i
  have hm : 2 * bell g ≤ 2 / w i * mix w Y t x := by
    have h := mul_le_mul_of_nonneg_left (component_le_mix w Y hw t i g)
      (div_nonneg (by norm_num : (0:ℝ) ≤ 2) (hw i).le)
    rw [← mul_assoc, div_mul_cancel₀ _ (hw i).ne'] at h
    exact h
  change posteriorSq w Y t x ≤ _
  apply le_of_mul_le_mul_right _ (mix_pos w Y hw hw1 t x)
  rw [posteriorSq_mul_mix w Y hw hw1, add_mul]
  refine le_trans ?_ (add_le_add (le_refl _) hm)
  have htotal : 2 * bell g = ∑ j, w j * (2 * bell g) := by
    rw [← Finset.sum_mul, hw1, one_mul]
  rw [htotal]
  unfold mix
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := mul_le_mul_of_nonneg_left (bell_sq_diff_le (x - exp t * Y j) g) (hw j).le
  rw [show exp t * Y j - x = -(x - exp t * Y j) by ring, neg_sq]
  linarith only [h]

theorem sample_sq_le (t : ℝ) (i : Ω) (g : ℝ) :
    sample w Y t i g ^ 2 ≤ g^2 + 2 / w i :=
  (score_sq_le_posteriorSq w Y hw hw1 t _).trans (posteriorSq_le w Y hw hw1 t i g)

theorem info_abs_le (i : Ω) (t g : ℝ) :
    |info w Y i t g| ≤ g^2 + |log (w i)| := by
  let x := g + exp t * Y i
  have hp := mix_pos w Y hw hw1 t x
  have hlo := Real.log_le_log (mul_pos (hw i) (bell_pos g)) (component_le_mix w Y hw t i g)
  rw [Real.log_mul (hw i).ne' (bell_pos g).ne'] at hlo
  have hup := Real.log_nonpos hp.le (mix_le_one w Y hw hw1 t x)
  have hg : log (bell g) = -(g^2) / 2 := Real.log_exp _
  change |log (bell g / mix w Y t x)| ≤ _
  rw [Real.log_div (bell_pos g).ne' hp.ne', abs_le]
  constructor
  · linarith only [hg, hup, sq_nonneg g, abs_nonneg (log (w i))]
  · change log (w i) + log (bell g) ≤ log (mix w Y t x) at hlo
    linarith only [hlo, neg_le_abs (log (w i)), sq_nonneg g]

theorem infoRate_abs_le (i : Ω) (t g : ℝ) :
    |infoRate w Y i t g| ≤ 2 * (g^2 + 2 / w i) := by
  have hp : 0 ≤ posteriorSq w Y t (g + exp t * Y i) :=
    (sq_nonneg _).trans (score_sq_le_posteriorSq w Y hw hw1 t _)
  have hs := sample_sq_le w Y hw hw1 t i g
  have hu := posteriorSq_le w Y hw hw1 t i g
  have hw' : (0 : ℝ) ≤ 2 / w i := div_nonneg (by norm_num) (hw i).le
  unfold infoRate
  rw [abs_le]
  constructor
  · linarith only [hp, hs, hw', sq_nonneg (g + sample w Y t i g), sq_nonneg g]
  · linarith only [hu, hs, hw', sq_nonneg (g - sample w Y t i g)]

omit hw hw1 [Fintype Ω] in
private theorem component_derivative (i j : Ω) (t g : ℝ) :
    HasDerivAt (fun r => w j * bell (g + exp r * Y i - exp r * Y j))
      (-(w j * bell (g + exp t * Y i - exp t * Y j) *
        ((exp t * Y j - (g + exp t * Y i))^2 + g * (exp t * Y j - (g + exp t * Y i))))) t := by
  have hz := ((hasDerivAt_const t g).add ((Real.hasDerivAt_exp t).mul_const (Y i))).sub
    ((Real.hasDerivAt_exp t).mul_const (Y j))
  have h := (((hz.fun_pow 2).neg.div_const 2).exp).const_mul (w j)
  unfold bell
  convert h using 1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

/-- Differentiation follows the moving observation, not a fixed point in space. -/
theorem info_hasDerivAt (i : Ω) (t g : ℝ) :
    HasDerivAt (fun r => info w Y i r g) (infoRate w Y i t g) t := by
  let x := g + exp t * Y i
  have hm := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => component_derivative w Y i j t g)
  have hlog := hm.log (mix_pos w Y hw hw1 t x).ne'
  have h := (hasDerivAt_const t (log (bell g))).sub hlog
  have eq : (fun r => info w Y i r g) =
      (fun r => log (bell g) - log (mix w Y r (g + exp r * Y i))) := by
    funext r
    exact Real.log_div (bell_pos g).ne' (mix_pos w Y hw hw1 r _).ne'
  rw [eq]
  convert h using 1
  change posteriorSq w Y t x + g * score w Y t x =
    0 - (∑ j, -(w j * bell (x - exp t * Y j) *
      ((exp t * Y j - x)^2 + g * (exp t * Y j - x)))) / mix w Y t x
  rw [Finset.sum_neg_distrib, neg_div, sub_neg_eq_add, zero_add,
    eq_div_iff (mix_pos w Y hw hw1 t x).ne', add_mul, mul_assoc,
    posteriorSq_mul_mix w Y hw hw1, score_mul_mix w Y hw hw1, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

end EntropyIncrements.Gauss
