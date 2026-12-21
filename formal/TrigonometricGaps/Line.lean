import TrigonometricGaps.Band
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Laplace integrals on a single horizontal line. The resolvent identity
requires only moments at two interior points, one on either side of the
point where the derivative is taken.
-/

noncomputable section
open Set MeasureTheory Filter

namespace TrigonometricGaps.Exchange

def point (t u : ℝ) : ℂ := (u : ℂ) + pole t

def sample (t : ℝ) (f : ℂ → ℂ) (x u : ℝ) : ℂ :=
  f (point t u) * Complex.exp (point t u * x)

def line (μ : Measure ℝ) (t : ℝ) (f : ℂ → ℂ) (x : ℝ) : ℂ :=
  ∫ u, sample t f x u ∂μ

def Regular (μ : Measure ℝ) (t b : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ x ∈ Ioo (-b) b, Integrable (sample t f x) μ

variable {μ : Measure ℝ} {f : ℂ → ℂ} {t b j s n : ℝ}

theorem norm_sample (t x u : ℝ) (f : ℂ → ℂ) :
    ‖sample t f x u‖ = ‖f (point t u)‖ * Real.exp (u*x) := by
  simp [sample, point, Complex.norm_exp]

@[simp] theorem norm_wave (n x : ℝ) : ‖wave n x‖ = 1 := by
  simp [wave, Complex.norm_exp]

private theorem denom_bound (t u n : ℝ) :
    |t - n| ≤ ‖point t u - pole n‖ := by
  simpa [point] using Complex.abs_im_le_norm (point t u - pole n)

theorem Regular.div (hf : Regular μ t b f) (hne : t ≠ n) :
    Regular μ t b (fraction n f) := by
  intro x hx
  have h := hf x hx
  have hex : sample t (fraction n f) x =
      fun u => sample t f x u / (point t u - pole n) := by
    ext1
    simp only [sample, fraction, div_mul_eq_mul_div]
  rw [hex]
  have hmeas : AEStronglyMeasurable (fun u => point t u - pole n) μ := by
    unfold point
    fun_prop
  apply (h.norm.div_const |t-n|).mono' ((h.aemeasurable.div hmeas.aemeasurable).aestronglyMeasurable)
  filter_upwards with u
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (abs_pos.mpr (sub_ne_zero.mpr hne))
    (denom_bound _ _ _)

private theorem local_bound (t n u : ℝ) (f : ℂ → ℂ) {l r y : ℝ}
    (hy : y ∈ Ioo l r) :
    ‖wave (-n) y * sample t f y u‖ ≤
      ‖sample t f l u‖ + ‖sample t f r u‖ := by
  rw [norm_mul, norm_wave, one_mul, norm_sample, norm_sample, norm_sample]
  rcases le_total 0 u with hu | hu
  · exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2.le hu)) (norm_nonneg _))
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy.1.le hu)) (norm_nonneg _))
      (by positivity)

private theorem sample_derivative (hne : t ≠ n) (f : ℂ → ℂ) (u x : ℝ) :
    HasDerivAt (fun y => wave (-n) y * sample t (fraction n f) y u)
      (wave (-n) x * sample t f x u) x := by
  have hd : point t u - pole n ≠ 0 :=
    norm_pos_iff.mp ((abs_pos.mpr (sub_ne_zero.mpr hne)).trans_le (denom_bound t u n))
  have hc : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  have he := ((hc.const_mul (point t u)).cexp).const_mul (fraction n f (point t u))
  convert (wave_deriv (-n) x).mul he using 1
  simp only [sample, fraction, pole_neg, mul_one]
  field_simp
  ring

theorem pull (c : ℂ) (v : ℝ → ℂ) :
    (∫ u, c * v u ∂μ) = c * ∫ u, v u ∂μ := integral_const_mul c v

theorem Regular.resolves (hf : Regular μ t b f) (hne : t ≠ n) :
    Resolves b n (line μ t f) (line μ t (fraction n f)) := by
  intro x hx
  obtain ⟨l, hl, hlx⟩ := exists_between hx.1
  obtain ⟨r, hxr, hr⟩ := exists_between hx.2
  have hdiv := hf.div hne
  have hint (y : ℝ) (hy : y ∈ Ioo (-b) b) :
      Integrable (fun u => wave (-n) y * sample t (fraction n f) y u) μ :=
    (hdiv y hy).const_mul _
  have hleft := hf l ⟨hl, hlx.trans hx.2⟩
  have hright := hf r ⟨hx.1.trans hxr, hr⟩
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y u => wave (-n) y * sample t (fraction n f) y u)
    (F' := fun y u => wave (-n) y * sample t f y u)
    (Ioo_mem_nhds hlx hxr)
    ((eventually_mem_set.mpr (Ioo_mem_nhds hx.1 hx.2)).mono fun y hy =>
      (hint y hy).aestronglyMeasurable)
    (hint x hx) ((hf x hx).const_mul _).aestronglyMeasurable
    (ae_of_all μ fun u _ hy => local_bound t n u f hy)
    (hleft.norm.add hright.norm)
    (ae_of_all μ fun u y _ => sample_derivative hne f u y)
  simpa only [line, ← pull] using hd.2

theorem sample_move (j s t x u : ℝ) (f : ℂ → ℂ) :
    sample t (move j s f) x u = sample t f x u + residue j s *
      (sample t (fraction j f) x u - sample t (fraction (-j) f) x u) := by
  unfold sample move
  ring

theorem Regular.next (hf : Regular μ t b f) (h₁ : t ≠ j) (h₂ : t ≠ -j) (s : ℝ) :
    Regular μ t b (move j s f) := by
  intro x hx
  have h := (hf x hx).add (((hf.div h₁ x hx).sub (hf.div h₂ x hx)).const_mul (residue j s))
  exact h.congr (ae_of_all μ fun u => (sample_move j s t x u f).symm)

theorem Regular.line_next (hf : Regular μ t b f) (h₁ : t ≠ j) (h₂ : t ≠ -j)
    (s : ℝ) (x : ℝ) (hx : x ∈ Ioo (-b) b) :
    line μ t (move j s f) x = line μ t f x + residue j s *
      (line μ t (fraction j f) x - line μ t (fraction (-j) f) x) := by
  have h := hf.div h₁ x hx
  have k := hf.div h₂ x hx
  unfold line
  simp_rw [sample_move]
  have hs : Integrable (fun u => sample t (fraction j f) x u - sample t (fraction (-j) f) x u) μ :=
    h.sub k
  rw [integral_add (hf x hx) (hs.const_mul (residue j s)), ← integral_sub h k,
    ← pull]

end TrigonometricGaps.Exchange
