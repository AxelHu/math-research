import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic

/-! The positive Gaussian frequency majorant and its exact inverse
kernel in the real inner-product space of the transverse estimate. -/
noncomputable section
namespace ConditionalPowers.GaussianMajorant
open MeasureTheory
open scoped RealInnerProductSpace FourierTransform
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def weight (b : ℝ) (v : V) : ℝ := Real.exp (-b * ‖v‖^2)
def strength (b : ℝ) (d : ℕ) : ℝ := (Real.pi/b)^((d:ℝ)/2)
def kernel (b : ℝ) (u v : V) : ℝ :=
  strength b (Module.finrank ℝ V)*Real.exp (-Real.pi^2*dist u v^2/b)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A scaled Gaussian bounds the indicator on the entire requested
frequency ball, with a constant independent of radius when its
coefficient is scaled as the inverse square of that radius. -/
theorem one_le_dilated_weight {b R : ℝ} (hb : 0≤b) {v : V} (hv : ‖v‖ ≤ R) :
    1 ≤ Real.exp (b*R^2)*weight b v := by
  rw [weight,←Real.exp_add,←Real.exp_zero]
  apply Real.exp_le_exp.mpr
  have hs := pow_le_pow_left₀ (norm_nonneg v) hv 2
  nlinarith only [mul_le_mul_of_nonneg_left hs hb]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem kernel_nonneg {b : ℝ} (hb : 0<b) (u v : V) : 0≤kernel b u v := by
  unfold kernel strength
  positivity

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem kernel_bounded {b : ℝ} (hb : 0<b) (u v : V) :
    kernel b u v ≤ strength b (Module.finrank ℝ V) := by
  unfold kernel
  have hc : 0 ≤ strength b (Module.finrank ℝ V) := by unfold strength; positivity
  have hExp : Real.exp (-Real.pi^2*dist u v^2/b) ≤ 1 := by
    rw [←Real.exp_zero]
    apply Real.exp_le_exp.mpr
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)) hb.le
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hExp hc

/-- The inverse Fourier kernel is exactly real, positive and
Gaussian, with the dimension-dependent scaling explicit. -/
theorem fourier_weight_eq_kernel {b : ℝ} (hb : 0<b) (u v : V) :
    𝓕 (fun w : V => (weight b w : ℂ)) (u-v) = (kernel b u v : ℂ) := by
  have h0 : 0 < (b : ℂ).re := by simpa using hb
  have eq := fourier_gaussian_innerProductSpace h0 (u-v)
  have hh : (fun w : V => (weight b w : ℂ)) =
      (fun w : V => Complex.exp (-(b:ℂ)* (‖w‖:ℂ)^2)) := by
    funext w
    simp only [weight,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow]
  rw [hh,eq,kernel,strength,dist_eq_norm]
  push_cast
  rw [Complex.ofReal_cpow (by positivity : 0 ≤ Real.pi/b)]
  push_cast
  ring_nf

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The Gaussian decays at least geometrically across dyadic shells.
Its actual decay is much faster than what this bound requires. -/
theorem kernel_dyadic {b r : ℝ} (hb : 0<b) (hr : 0<r) (z x : V) (n : ℕ)
    (hx : x ∉ Metric.closedBall z (r*(2:ℝ)^n)) :
    kernel b z x ≤ strength b (Module.finrank ℝ V) *
      Real.exp (-Real.pi^2*r^2/b)^(n+1) := by
  have hDist : r*(2:ℝ)^n < dist z x := by
    rw [dist_comm]
    exact lt_of_not_ge fun hl => hx (Metric.mem_closedBall.mpr hl)
  have hFour (m : ℕ) : (m:ℝ)+1 ≤ (4:ℝ)^m := by
    induction m with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
      linarith
  have hEq : (r*(2:ℝ)^n)^2 = r^2*(4:ℝ)^n := by
    rw [mul_pow,← pow_mul, Nat.mul_comm,pow_mul]
    norm_num
  have hx2 : r^2*((n:ℝ)+1) ≤ dist z x^2 := by
    refine (mul_le_mul_of_nonneg_left (hFour n) (sq_nonneg r)).trans ?_
    rw [← hEq]
    exact pow_le_pow_left₀ (by positivity) hDist.le 2
  unfold kernel
  rw [← Real.exp_nat_mul, Nat.cast_succ]
  apply mul_le_mul_of_nonneg_left _ (by unfold strength; positivity)
  apply Real.exp_le_exp.mpr
  have hcoef : 0 ≤ Real.pi^2/b := by positivity
  have hneg := mul_le_mul_of_nonneg_left hx2 hcoef
  linarith only [hneg,
    show -Real.pi^2*dist z x^2/b=-(Real.pi^2/b*dist z x^2) by ring,
    show ((n:ℝ)+1)*(-Real.pi^2*r^2/b)=-(Real.pi^2/b*(r^2*((n:ℝ)+1))) by ring]

end ConditionalPowers.GaussianMajorant
