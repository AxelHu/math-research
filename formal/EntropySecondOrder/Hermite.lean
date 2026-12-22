import EntropySecondOrder.ExpMoment

/-!
# Normalized Hermite modes with the score sign

We use the three-term recurrence in the real polynomial ring. Differentiating
the exponential moments once advances the degree. No infinite exchange of
derivatives and series enters the orthogonality argument.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
namespace Normal
open Polynomial

def he : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n+2 => X * he (n+1) - C ((n:ℝ)+1) * he n

@[simp] theorem he_zero : he 0 = 1 := by rw [he]
@[simp] theorem he_one : he 1 = X := by rw [he]

theorem he_step (n : ℕ) : he (n+1) = X * he n - C (n:ℝ) * he (n-1) := by
  cases n with
  | zero => simp
  | succ n => rw [he, Nat.cast_succ, Nat.succ_sub_one]

theorem midstep (n : ℕ) : X * he n = he (n+1) + C (n:ℝ) * he (n-1) := by
  rw [he_step n,sub_add_cancel]

theorem tilt_deriv (s : ℝ) : HasDerivAt tilt (tilt s * s) s := by
  unfold tilt
  convert (((hasDerivAt_id' s).fun_pow 2).div_const 2).exp using 1
  norm_num

theorem he_moment (n : ℕ) (s : ℝ) : moment (he n) s = tilt s * (-s)^n := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    cases n with
    | zero =>
      have h := mean_vec s
      change ⟪vec 0,(exp_mem s).toLp _⟫ = tilt s at h
      rw [mean_toLp] at h
      simpa only [he_zero,moment,eval_one,one_mul,pow_zero,mul_one] using h
    | succ n =>
      have hd := moment_deriv (he n) s
      rw [show moment (he n) = fun t => tilt t * (-t)^n from funext (ih n (by omega))] at hd
      have hu := hd.unique ((tilt_deriv s).mul ((hasDerivAt_id' s).neg.fun_pow n))
      rw [midstep,moment_add,moment_scale,ih (n-1) (by omega)] at hu
      simp only [pow_succ,Pi.neg_apply] at hu ⊢
      linarith only [hu]

theorem he_mean (n : ℕ) :
    (∫ g : ℝ, (he n).eval (-g) ∂std) = if n=0 then 1 else 0 := by
  rw [← moment_zero,he_moment]
  by_cases hn : n=0
  · simp [hn,tilt]
  · simp [hn,tilt,zero_pow hn]

def size (n : ℕ) : ℝ := √(n.factorial:ℝ)

theorem size_pos (n : ℕ) : 0 < size n := by
  unfold size
  positivity

theorem size_sq (n : ℕ) : size n ^ 2 = n.factorial := by
  rw [size,sq_sqrt (by positivity)]

@[simp] theorem size_zero : size 0 = 1 := by simp [size]
@[simp] theorem size_one : size 1 = 1 := by simp [size]

def poly (n : ℕ) := C (size n)⁻¹ * he n

def mode (n : ℕ) : H := (polynomial_mem (poly n)).toLp _

theorem mode_ae (n : ℕ) : ⇑(mode n) =ᵐ[std] fun x => (poly n).eval (-x) :=
  (polynomial_mem (poly n)).coeFn_toLp

@[simp] theorem poly_zero : poly 0 = 1 := by simp [poly]
@[simp] theorem poly_one : poly 1 = X := by simp [poly]

theorem moment_mode (n : ℕ) (s : ℝ) :
    ⟪mode n,vec s⟫ = tilt s * (-s)^n / size n := by
  rw [mode,vec,inner_toLp]
  change moment (poly n) s = _
  rw [poly,moment_scale,he_moment]
  ring

end Normal
end EntropySecondOrder
