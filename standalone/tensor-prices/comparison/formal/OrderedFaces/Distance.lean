module

public import OrderedTransfer
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-!
# Chord distance for additive phases

Integer linear combinations increase chord distance by at most
the sum of the absolute coefficients. Conversely one can choose
a root of a specified phase without increasing chord distance.
-/

noncomputable section
namespace OrderedPhases.Power.Faces

def delta (t : UnitAddCircle) := chord t.toCircle

theorem delta_nonneg (t : UnitAddCircle) : 0 ≤ delta t := norm_nonneg _

@[simp] theorem delta_zero : delta 0 = 0 := by simp [delta, chord]

@[simp] theorem delta_neg (t : UnitAddCircle) : delta (-t) = delta t := by
  rw [delta, AddCircle.toCircle_neg, ← one_mul (t.toCircle)⁻¹, chord_div,
    Circle.coe_one, norm_sub_rev]
  rfl

theorem delta_add (s t : UnitAddCircle) : delta (s+t) ≤ delta s + delta t := by
  unfold delta
  rw [AddCircle.toCircle_add]
  exact chord_mul _ _

theorem delta_sub (s t : UnitAddCircle) : delta (s-t) ≤ delta s + delta t := by
  simpa only [sub_eq_add_neg, delta_neg] using delta_add s (-t)

theorem delta_nsmul (n : ℕ) (t : UnitAddCircle) :
    delta (n • t) ≤ n * delta t := by
  rw [delta, AddCircle.toCircle_nsmul, Residues.chord_power]
  exact mul_le_mul_of_nonneg_right (Residues.geometric_le _ _) (delta_nonneg t)

theorem delta_zsmul (n : ℤ) (t : UnitAddCircle) :
    delta (n • t) ≤ n.natAbs * delta t := by
  cases n with
  | ofNat n => simpa using delta_nsmul n t
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) from rfl, neg_smul,
      delta_neg, natCast_zsmul, Int.natAbs_neg, Int.natAbs_natCast]
    exact delta_nsmul (n+1) t

private theorem circle_re (t : ℝ) : ((Circle.exp t : Circle) : ℂ).re = Real.cos t := by
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.ofReal_re, zero_mul, mul_zero, sub_zero, add_zero]

theorem root (n : ℤ) (hn : n ≠ 0) (t : UnitAddCircle) :
    ∃ r : UnitAddCircle, n • r = t ∧ delta r ≤ delta t := by
  let a := Complex.arg (t.toCircle : ℂ)
  have he : Circle.exp a = t.toCircle := Circle.exp_arg _
  have hc : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  refine ⟨angle (Circle.exp (a / n)), ?_, ?_⟩
  · apply AddCircle.injective_toCircle one_ne_zero
    rw [AddCircle.toCircle_zsmul, exp_angle, ← Circle.exp_zsmul, zsmul_eq_mul,
      mul_div_cancel₀ a (by exact_mod_cast hn)]
    exact he
  have ha : |a / n| ≤ |a| := by
    rw [abs_div]
    exact div_le_self (abs_nonneg _) hc
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (Complex.abs_arg_le_pi (t.toCircle : ℂ)) ha
  rw [Real.cos_abs, Real.cos_abs] at h
  refine le_of_sq_le_sq ?_ (delta_nonneg t)
  unfold delta
  rw [exp_angle, ← he, chord_eq, chord_eq, circle_re, circle_re]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) (by norm_num)

variable {X : Type} [Fintype X]

omit [Fintype X] in
theorem delta_sum (s : Finset X) (f : X → UnitAddCircle) :
    delta (∑ x ∈ s, f x) ≤ ∑ x ∈ s, delta (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (delta_add _ _).trans (add_le_add_right ih _)

def weight (z : X → ℤ) : ℝ := ∑ x, ((z x).natAbs : ℝ)

theorem weight_nonneg (z : X → ℤ) : 0 ≤ weight z :=
  Finset.sum_nonneg (fun _ _ => by positivity)

theorem delta_eval (z : X → ℤ) (t : X → UnitAddCircle) {b d : ℝ}
    (hb : 0 ≤ b) (h : ∀ x, z x ≠ 0 → b * delta (t x) ≤ d) :
    b * delta (eval t z) ≤ weight z * d := by
  refine (mul_le_mul_of_nonneg_left (delta_sum Finset.univ (fun x => z x • t x)) hb).trans ?_
  rw [Finset.mul_sum, weight, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  by_cases hz : z x = 0
  · simp [hz]
  refine (mul_le_mul_of_nonneg_left (delta_zsmul _ _) hb).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h x hz) (by positivity)

end OrderedPhases.Power.Faces
