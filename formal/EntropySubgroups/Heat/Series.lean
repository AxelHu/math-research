import EntropySubgroups.Heat.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries

/-!
# Local uniform convergence of the wrapped Gaussian kernels

On each bounded time and space rectangle, all three series are dominated
by one constant times the summable sequence 1 / (1 + n²). The majorant
also justifies differentiating the series in either variable.
-/

noncomputable section

open ProbabilityTheory Real Filter Set
open scoped Topology

namespace EntropySubgroups.Heat

theorem line_pos (t x : ℝ) : 0 < line t x :=
  mul_pos (exp_pos t) (gaussianPDFReal_pos _ _ _ one_ne_zero)

theorem line_eq (t x : ℝ) :
    line t x = exp t * (√(2 * π))⁻¹ * exp (-(exp t * x)^2 / 2) := by
  simp only [line, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc]

namespace Series

def first (t x : ℝ) : ℝ := line t x * (-(exp t * x))
def second (t x : ℝ) : ℝ := line t x * ((exp t * x)^2 - 1)

/-- The same two hypotheses will be used for convergence and for
termwise differentiation, applied to the requested derivative. -/
structure Controlled (A : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous (fun z : ℝ × ℝ => A z.1 z.2)
  bound : ∀ t x, ‖A t x‖ ≤ line t x * (1 + (exp t * x)^2)

theorem line_controlled : Controlled line := by
  constructor
  · simp only [line_eq]
    fun_prop
  · intro t x
    rw [Real.norm_of_nonneg (line_pos t x).le]
    exact le_mul_of_one_le_right (line_pos t x).le (le_add_of_nonneg_right (sq_nonneg _))

theorem first_controlled : Controlled first := by
  constructor
  · simp only [first, line_eq]
    fun_prop
  · intro t x
    rw [Real.norm_eq_abs, first, abs_mul, abs_neg, abs_of_pos (line_pos t x)]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (line_pos t x).le
    constructor <;> linarith only [sq_nonneg (exp t * x - 1), sq_nonneg (exp t * x + 1)]

theorem second_controlled : Controlled second := by
  constructor
  · simp only [second, line_eq]
    fun_prop
  · intro t x
    rw [Real.norm_eq_abs, second, abs_mul, abs_of_pos (line_pos t x)]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (line_pos t x).le
    constructor <;> linarith only [sq_nonneg (exp t * x)]

private theorem gaussian_bound (z : ℝ) : (1 + z^2)^2 * exp (-z^2 / 2) ≤ 16 := by
  have h : 1 + z^2 ≤ 4 * exp (z^2 / 4) := by
    linarith only [add_one_le_exp (z^2 / 4)]
  calc
    _ ≤ (4 * exp (z^2 / 4))^2 * exp (-z^2 / 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2) (exp_pos _).le
    _ = 16 := by
      rw [mul_pow, ← exp_nat_mul, mul_assoc, ← exp_add,
        show (↑(2 : ℕ) : ℝ) * (z^2 / 4) + -z^2 / 2 = 0 by push_cast; ring, exp_zero]
      norm_num

private def factor (R : ℝ) : ℝ := 1 + 2 * R^2 + 2 * (exp R)^2

private theorem shift_bound {R t x : ℝ} (ht : t ∈ Ioo (-R) R) (hx : x ∈ Ioo (-R) R)
    (n : ℤ) :
    1 + (n : ℝ)^2 ≤ factor R * (1 + (exp t * (x + n))^2) := by
  let z := exp t * (x + n)
  have he : exp (-t) ≤ exp R := exp_le_exp.mpr (by linarith only [ht.1])
  have hi : exp (-t) * z = x + n := by
    unfold z
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  have hsq : (x + (n : ℝ))^2 ≤ (exp R)^2 * z^2 := by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le he 2) (sq_nonneg z)
    rw [← mul_pow, hi] at h
    exact h
  have hx2 : x^2 ≤ R^2 := sq_le_sq' hx.1.le hx.2.le
  change 1 + (n : ℝ)^2 ≤ factor R * (1 + z^2)
  unfold factor
  linarith only [hsq, hx2, sq_nonneg (2 * x + (n : ℝ)), sq_nonneg z, sq_nonneg (R * z),
    sq_nonneg (exp R)]

def envelope (R : ℝ) (n : ℤ) : ℝ :=
  exp R * (√(2 * π))⁻¹ * factor R * 16 * (1 / (1 + (n : ℝ)^2))

theorem envelope_summable (R : ℝ) : Summable (envelope R) := by
  have h : Summable (fun n : ℤ => (1 : ℝ) / (1 + (n : ℝ)^2)) := by
    refine Summable.of_norm_bounded_eventually
      (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)) ?_
    filter_upwards [eventually_cofinite_ne (0 : ℤ)] with n hn
    rw [Real.norm_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_left zero_le_one)
  exact h.mul_left _

variable {A : ℝ → ℝ → ℝ}

theorem Controlled.le_envelope (h : Controlled A) {R t x : ℝ}
    (ht : t ∈ Ioo (-R) R) (hx : x ∈ Ioo (-R) R) (n : ℤ) :
    ‖A t (x + n)‖ ≤ envelope R n := by
  let z := exp t * (x + n)
  have hfact : 0 ≤ factor R := by unfold factor; positivity
  unfold envelope
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity : 0 < 1 + (n : ℝ)^2)]
  have hp := line_pos t (x + n)
  calc
    _ ≤ line t (x + n) * (1 + z^2) * (factor R * (1 + z^2)) :=
      mul_le_mul (h.bound t _) (shift_bound ht hx n) (by positivity) (by positivity)
    _ = exp t * (√(2 * π))⁻¹ * factor R * ((1 + z^2)^2 * exp (-z^2 / 2)) := by
      rw [line_eq]
      unfold z
      ring
    _ ≤ _ := by
      have he := exp_le_exp.mpr ht.2.le
      have hg := gaussian_bound z
      gcongr

theorem box (t x : ℝ) : ∃ R : ℝ, t ∈ Ioo (-R) R ∧ x ∈ Ioo (-R) R := by
  refine ⟨|t| + |x| + 1, ?_, ?_⟩
  · constructor <;> linarith only [le_abs_self t, neg_le_abs t, abs_nonneg x]
  · constructor <;> linarith only [le_abs_self x, neg_le_abs x, abs_nonneg t]

theorem Controlled.summable (h : Controlled A) (t x : ℝ) :
    Summable (fun n : ℤ => A t (x + n)) := by
  obtain ⟨R, ht, hx⟩ := box t x
  exact Summable.of_norm_bounded (envelope_summable R) (h.le_envelope ht hx)

theorem Controlled.continuous (h : Controlled A) :
    Continuous (fun z : ℝ × ℝ => ∑' n : ℤ, A z.1 (z.2 + n)) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, x⟩
  obtain ⟨R, ht, hx⟩ := box t x
  have hc (n : ℤ) : Continuous (fun z : ℝ × ℝ => A z.1 (z.2 + n)) := by
    have h' := h.cont.comp (show Continuous (fun z : ℝ × ℝ => (z.1, z.2 + n)) by fun_prop)
    simpa only [Function.comp_def] using h'
  refine (continuousOn_tsum (s := Ioo (-R) R ×ˢ Ioo (-R) R)
    (fun n : ℤ => (hc n).continuousOn) (envelope_summable R)
    (fun n z hz => h.le_envelope hz.1 hz.2 n)).continuousAt ?_
  exact (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨ht, hx⟩

theorem periodize (f : ℝ → ℝ) :
    Function.Periodic (fun x => ∑' n : ℤ, f (x + n)) 1 := by
  intro x
  have h (n : ℤ) : Equiv.addLeft (1 : ℤ) n = 1 + n := rfl
  simpa only [h, Int.cast_add, Int.cast_one, add_assoc] using
    (Equiv.addLeft (1 : ℤ)).tsum_eq (fun n : ℤ => f (x + n))

end Series

open Series

theorem k_summable (t x : ℝ) : Summable (fun n : ℤ => line t (x + n)) :=
  line_controlled.summable t x

theorem k₁_summable (t x : ℝ) :
    Summable (fun n : ℤ => line t (x + n) * (-(exp t * (x + n)))) :=
  first_controlled.summable t x

theorem k₂_summable (t x : ℝ) :
    Summable (fun n : ℤ => line t (x + n) * ((exp t * (x + n))^2 - 1)) :=
  second_controlled.summable t x

theorem k_pos (t x : ℝ) : 0 < k t x :=
  (k_summable t x).tsum_pos (fun _ => (line_pos _ _).le) 0 (line_pos _ _)

theorem k_joint_continuous : Continuous (fun z : ℝ × ℝ => k z.1 z.2) :=
  line_controlled.continuous

theorem k₁_joint_continuous : Continuous (fun z : ℝ × ℝ => k₁ z.1 z.2) :=
  first_controlled.continuous

theorem k₂_joint_continuous : Continuous (fun z : ℝ × ℝ => k₂ z.1 z.2) :=
  second_controlled.continuous

theorem k_continuous (t : ℝ) : Continuous (k t) := by
  have h := k_joint_continuous.comp (show Continuous (fun x : ℝ => (t, x)) by fun_prop)
  simpa only [Function.comp_def] using h

theorem k₁_continuous (t : ℝ) : Continuous (k₁ t) := by
  have h := k₁_joint_continuous.comp (show Continuous (fun x : ℝ => (t, x)) by fun_prop)
  simpa only [Function.comp_def] using h

theorem k₂_continuous (t : ℝ) : Continuous (k₂ t) := by
  have h := k₂_joint_continuous.comp (show Continuous (fun x : ℝ => (t, x)) by fun_prop)
  simpa only [Function.comp_def] using h

theorem k_periodic (t : ℝ) : Function.Periodic (k t) 1 := periodize (line t)
theorem k₁_periodic (t : ℝ) : Function.Periodic (k₁ t) 1 := periodize (first t)
theorem k₂_periodic (t : ℝ) : Function.Periodic (k₂ t) 1 := periodize (second t)

end EntropySubgroups.Heat
