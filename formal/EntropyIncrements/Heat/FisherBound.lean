import EntropyIncrements.Heat.Moments

/-!
# A common bound for derivatives of finite Gaussian channels

An integral against the standard Gaussian defines our sole constant.
It is independent of the alphabet, signal, weights and time. For
differentiation under a single integral we use a separate bound which
may depend on the probability of the generating label.
-/

noncomputable section

open MeasureTheory Real Finset Filter
open scoped Topology NNReal

namespace EntropyIncrements.Gauss

/-- A single absolute constant for both derivatives of the Fisher curve. -/
def fisherCurvatureBound : ℝ≥0 :=
  ⟨360 * ((1 + ∫ g : ℝ, g^8 ∂std) + ∫ g : ℝ, g^8 ∂std), by
    have h : 0 ≤ ∫ g : ℝ, g^8 ∂std := integral_nonneg (fun g => by positivity)
    positivity⟩

namespace Moving

variable {Ω : Type*} [Fintype Ω]

/-- Its expectation is the same absolute constant at every time. -/
def budget (w Y : Ω → ℝ) (i : Ω) (t g : ℝ) : ℝ :=
  360 * ((1 + g^8) + posteriorPower w Y 8 t (g + exp t * Y i))

/-- A labelwise majorant for exchanging differentiation and integration. -/
def guard (p g : ℝ) : ℝ :=
  360 * ((1 + g^8) + (16 * g^8 + 16^4 / p))

theorem guard_integrable (p : ℝ) : Integrable (guard p) std :=
  (((integrable_const 1).add std_eighth_integrable).add
    ((std_eighth_integrable.const_mul 16).add (integrable_const (16^4 / p)))).const_mul 360

variable (w Y : Ω → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
include hw hw1

theorem budget_le_guard (i : Ω) (t g : ℝ) : budget w Y i t g ≤ guard (w i) g :=
  mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (posteriorEighth_le w Y hw hw1 t i g))
    (by norm_num)

theorem budget_integrable (i : Ω) (t : ℝ) : Integrable (budget w Y i t) std :=
  (((integrable_const 1).add std_eighth_integrable).add
    (posteriorEighth_integrable w Y hw hw1 t i)).const_mul 360

theorem budget_mean (t : ℝ) :
    (∑ i, w i * ∫ g, budget w Y i t g ∂std) = (fisherCurvatureBound : ℝ) := by
  let m := ∫ g : ℝ, g^8 ∂std
  have he (i : Ω) :
      w i * (∫ g, budget w Y i t g ∂std) =
      360 * (w i * (1 + m) + w i * ∫ g, posteriorPower w Y 8 t (g + exp t * Y i) ∂std) := by
    unfold budget
    have h : Integrable (fun g : ℝ => 1 + g^8) std :=
      (integrable_const 1).add std_eighth_integrable
    rw [integral_const_mul, integral_add h (posteriorEighth_integrable w Y hw hw1 t i),
      integral_add (integrable_const _) std_eighth_integrable]
    simp only [integral_const, probReal_univ, one_smul]
    dsimp only [m]
    ring
  simp_rw [he]
  rw [← mul_sum, sum_add_distrib, ← sum_mul, hw1, one_mul, posteriorEighth_mean w Y hw hw1]
  rfl

/-- The same domination gives a uniform bound on the absolute mean. -/
theorem mean_bound (f : Ω → ℝ → ℝ) (t : ℝ) (hf : ∀ i, Continuous (f i))
    (hb : ∀ i g, |f i g| ≤ budget w Y i t g) :
    |∑ i, w i * ∫ g, f i g ∂std| ≤ (fisherCurvatureBound : ℝ) := by
  rw [← budget_mean w Y hw hw1 t]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_pos (hw i)]
  refine mul_le_mul_of_nonneg_left ?_ (hw i).le
  have hnorm (g : ℝ) : ‖f i g‖ ≤ budget w Y i t g := by
    rw [Real.norm_eq_abs]
    exact hb i g
  have hi := (budget_integrable w Y hw hw1 i t).mono'
    (hf i).aestronglyMeasurable (ae_of_all _ hnorm)
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono hi.norm (budget_integrable w Y hw hw1 i t) hnorm)

end Moving

end EntropyIncrements.Gauss
