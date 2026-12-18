import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Arbitrary-order differentiation of the actual weighted law in a
bounded Fourier phase parameter. -/
noncomputable section
namespace ConditionalPowers.PhaseDerivatives

open MeasureTheory Filter Set
open scoped Topology
variable {X : Type*} [MeasurableSpace X]

def frequencyFactor (s : ℝ) : ℂ := (s:ℂ)*Complex.I

def phase (t s : ℝ) : ℂ := Complex.exp ((t:ℂ)*frequencyFactor s)

theorem norm_phase (t s : ℝ) : ‖phase t s‖=1 := by
  rw [phase,frequencyFactor,← mul_assoc,← Complex.ofReal_mul]
  exact Complex.norm_exp_ofReal_mul_I _

theorem phase_deriv (t s : ℝ) :
    HasDerivAt (fun u => phase u s) (phase t s * frequencyFactor s) t := by
  have harg : HasDerivAt (fun z : ℂ => z*frequencyFactor s) (frequencyFactor s) (t:ℂ) := by
    simpa only [id_eq,one_mul] using (hasDerivAt_id (t:ℂ)).mul_const (frequencyFactor s)
  have H : HasDerivAt (fun z : ℂ => Complex.exp (z*frequencyFactor s))
      (Complex.exp ((t:ℂ)*frequencyFactor s)*frequencyFactor s) (t:ℂ) :=
    (Complex.hasDerivAt_exp _).comp _ harg
  exact H.comp_ofReal

def momentTerm (s : X → ℝ) (f : X → ℂ) (n : ℕ) (t : ℝ) (x : X) :=
  (f x*(frequencyFactor (s x))^n)*phase t (s x)

omit [MeasurableSpace X] in
theorem momentTerm_deriv (s : X → ℝ) (f : X → ℂ) (n : ℕ) (x : X) (t : ℝ) :
    HasDerivAt (fun u => momentTerm s f n u x) (momentTerm s f (n+1) t x) t := by
  have H := (phase_deriv t (s x)).const_mul (f x*(frequencyFactor (s x))^n)
  convert H using 1
  simp only [momentTerm,pow_succ]
  ring

omit [MeasurableSpace X] in
theorem momentTerm_norm (s : X → ℝ) (f : X → ℂ) (n : ℕ) (t : ℝ) (x : X) :
    ‖momentTerm s f n t x‖=‖f x‖*|s x|^n := by
  simp only [momentTerm,frequencyFactor,norm_mul,norm_pow,Complex.norm_I,mul_one,norm_phase,
    Complex.norm_real,Real.norm_eq_abs]

theorem momentTerm_measurable (s : X → ℝ) (hs : Measurable s) (f : X → ℂ)
    (hf : Measurable f) (n : ℕ) (t : ℝ) :
    Measurable (momentTerm s f n t) := by
  unfold momentTerm phase frequencyFactor
  fun_prop

theorem momentTerm_integrable (μ : Measure X) [IsFiniteMeasure μ]
    (s : X → ℝ) (hs : Measurable s) (f : X → ℂ) (hf : Measurable f)
    {B R : ℝ} (hB : 0≤B)
    (hF : ∀ᵐ x ∂μ, ‖f x‖≤B) (hS : ∀ᵐ x ∂μ, |s x|≤R)
    (n : ℕ) (t : ℝ) : Integrable (momentTerm s f n t) μ := by
  apply Integrable.of_bound (momentTerm_measurable s hs f hf n t).aestronglyMeasurable (B*R^n)
  filter_upwards [hF,hS] with x hxF hxS
  rw [momentTerm_norm]
  exact mul_le_mul hxF (pow_le_pow_left₀ (abs_nonneg _) hxS _) (by positivity) hB

theorem differentiated_integral (μ : Measure X) [IsFiniteMeasure μ]
    (s : X → ℝ) (hs : Measurable s) (f : X → ℂ) (hf : Measurable f)
    {B R : ℝ} (hB : 0≤B)
    (hF : ∀ᵐ x ∂μ, ‖f x‖≤B) (hS : ∀ᵐ x ∂μ, |s x|≤R)
    (n : ℕ) (t : ℝ) :
    HasDerivAt (fun u => ∫ x, momentTerm s f n u x ∂μ)
      (∫ x, momentTerm s f (n+1) t x ∂μ) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s:=univ) (F:=momentTerm s f n) (F':=momentTerm s f (n+1))
    (bound:=fun _=>B*R^(n+1)) univ_mem ?_ (momentTerm_integrable μ s hs f hf hB hF hS n t)
    (momentTerm_measurable s hs f hf (n+1) t).aestronglyMeasurable ?_
    (integrable_const _) ?_).2
  · exact Filter.Eventually.of_forall fun u =>
      (momentTerm_measurable s hs f hf n u).aestronglyMeasurable
  · filter_upwards [hF,hS] with x hxF hxS
    intro u _
    rw [momentTerm_norm]
    exact mul_le_mul hxF (pow_le_pow_left₀ (abs_nonneg _) hxS _) (by positivity) hB
  · exact Filter.Eventually.of_forall fun x u _ => momentTerm_deriv s f n x u

/-- All parameter derivatives remain transforms of bounded
source weights, with the exact multiplicative monomial. -/
theorem iterated_phase_deriv (μ : Measure X) [IsFiniteMeasure μ]
    (s : X → ℝ) (hs : Measurable s) (f : X → ℂ) (hf : Measurable f)
    {B R : ℝ} (hB : 0≤B)
    (hF : ∀ᵐ x ∂μ, ‖f x‖≤B) (hS : ∀ᵐ x ∂μ, |s x|≤R)
    (n : ℕ) :
    iteratedDeriv n (fun t=>∫ x, f x*phase t (s x) ∂μ) =
      fun t=>∫ x, momentTerm s f n t x ∂μ := by
  induction n with
  | zero => simp only [iteratedDeriv_zero,momentTerm,pow_zero,mul_one]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    exact (differentiated_integral μ s hs f hf hB hF hS n t).deriv

end ConditionalPowers.PhaseDerivatives
