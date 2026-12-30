module

public import OrderedPhases.Gluing

@[expose] public section

/-!
# Conditional squaring by finite sums

The only analytic inequality needed here is nonnegativity of the
variance of a real random variable. A kernel is a family of row laws
that are constant on a fiber and reversible for the original law.
-/

noncomputable section
open scoped ComplexConjugate

namespace OrderedPhases.Power

variable {X A : Type} [Fintype X]

def average (μ : Law X) (f : X → ℂ) : ℂ := ∑ x, (μ.mass x : ℂ) * f x

def coupled (μ : Law X) (P : X → X → ℝ) (g : X → ℂ) : ℂ :=
  ∑ x, ∑ y, ((μ.mass x * P x y : ℝ) : ℂ) * (g x * conj (g y))

theorem variance (μ : Law X) (g : X → ℝ) :
    (∑ x, μ.mass x * g x)^2 ≤ ∑ x, μ.mass x * g x ^ 2 := by
  let t := ∑ x, μ.mass x * g x
  have hv : 0 ≤ ∑ x, μ.mass x * (g x - t)^2 :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (μ.nonneg _) (sq_nonneg _))
  have he (x : X) : μ.mass x * (g x - t)^2 =
      μ.mass x * g x ^ 2 - (μ.mass x * g x) * (2*t) + μ.mass x * t^2 := by ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    μ.total, one_mul] at hv
  dsimp [t] at hv
  linarith

theorem bounded_mean (μ : Law X) (f g : X → ℂ) (h : ∀ x, ‖f x‖ ≤ 1) :
    ‖average μ (fun x => f x * g x)‖^2 ≤ ∑ x, μ.mass x * ‖g x‖^2 := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    (variance μ (fun x => ‖g x‖))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro x _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (μ.nonneg _), norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (h _)) (μ.nonneg _)

structure Kernel (μ : Law X) (K : X → A) (P : X → X → ℝ) : Prop where
  total : ∀ x, ∑ y, P x y = 1
  balance : ∀ x y, μ.mass x * P x y = μ.mass y * P y x
  stable : ∀ x y, K x = K y → P x = P y
  zero : ∀ x y, K x ≠ K y → P x y = 0

def condMean (P : X → X → ℝ) (g : X → ℂ) (x : X) : ℂ :=
  ∑ y, (P x y : ℂ) * g y

namespace Kernel

variable {μ : Law X} {K : X → A} {P : X → X → ℝ}

theorem reduce (h : Kernel μ K P) (f g : X → ℂ)
    (hf : ∀ x y, K x = K y → f x = f y) :
    average μ (fun x => f x * condMean P g x) = average μ (fun x => f x * g x) := by
  have aux (x y : X) : (μ.mass x : ℂ) * (f x * ((P x y : ℂ) * g y)) =
      (P y x : ℂ) * ((μ.mass y : ℂ) * (f y * g y)) := by
    by_cases he : K x = K y
    · calc
        _ = ((μ.mass x * P x y : ℝ) : ℂ) * (f x * g y) := by push_cast; ring
        _ = _ := by rw [hf _ _ he, h.balance]; push_cast; ring
    simp [h.zero _ _ he, h.zero _ _ (Ne.symm he)]
  unfold average condMean
  simp only [Finset.mul_sum, aux]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Complex.ofReal_sum, h.total, Complex.ofReal_one, one_mul]

theorem square (h : Kernel μ K P) (g : X → ℂ) :
    coupled μ P g = ((∑ x, μ.mass x * ‖condMean P g x‖^2 : ℝ) : ℂ) := by
  let f := fun x => conj (condMean P g x)
  have hs : ∀ x y, K x = K y → f x = f y := by
    intro x y he
    simp only [f, condMean, h.stable x y he]
  calc
    _ = average μ (fun x => f x * g x) := by
      simp only [coupled, average, f, condMean, map_sum, map_mul, Complex.conj_ofReal,
        Finset.sum_mul, Finset.mul_sum, Complex.ofReal_mul]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = average μ (fun x => f x * condMean P g x) := (h.reduce f g hs).symm
    _ = _ := by
      rw [average, Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      exact congrArg ((μ.mass x : ℂ) * ·) (mul_comm _ _)

theorem cauchy (h : Kernel μ K P) (f g : X → ℂ)
    (hf : ∀ x y, K x = K y → f x = f y) (hb : ∀ x, ‖f x‖ ≤ 1) :
    ‖average μ (fun x => f x * g x)‖^2 ≤ ‖coupled μ P g‖ := by
  rw [← h.reduce f g hf, h.square, Complex.norm_real, Real.norm_of_nonneg]
  · exact bounded_mean _ _ _ hb
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (μ.nonneg _) (sq_nonneg _))

end Kernel

end OrderedPhases.Power
