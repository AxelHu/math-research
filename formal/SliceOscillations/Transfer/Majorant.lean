import SliceOscillations.Transfer.Marks

/-! A single transported majorant controls the error for a signed mark.
The section mass of its absolute value need not be bounded in angle.
Instead, use the eventual lower estimate on the transported unit interval. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Transfer.Majorant

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Affine Words Sections Tests Marks Averages.Offsets

def modulus (g : Space → ℝ) (z : Space) := |g z|

def bound (g : Space → ℝ) := modulus g + (2:ℝ) • liftMark (total (modulus g))

variable {g : Space → ℝ}

theorem mod_integrable (i : Integrable g area) : Integrable (modulus g) area := i.abs

theorem mod_measurable (m : Measurable g) : Measurable (modulus g) := m.abs

theorem total_measurable (m : Measurable g) : Measurable (total g) :=
  (m.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable

theorem lifting (m : Measurable g) : Measurable (liftMark (total g)) :=
  ((total_measurable m).comp measurable_fst).mul
    ((Hopf.marked measurableSet_Icc).comp measurable_snd)

theorem integrable_lift (i : Integrable g area) : Integrable (liftMark (total g)) area :=
  i.integral_prod_left.mul_prod (Hopf.integrable_ind measurableSet_Icc measure_Icc_lt_top.ne)

theorem integral_lift (i : Integrable g area) :
    (∫ z, liftMark (total g) z ∂area) = ∫ z, g z ∂area := by
  unfold liftMark
  rw [integral_prod_mul,Hopf.cost measurableSet_Icc,
    Real.volume_real_Icc_of_le (by norm_num : (0:ℝ) ≤ 1),sub_zero,mul_one]
  exact (integral_prod _ i).symm

theorem measurable (m : Measurable g) : Measurable (bound g) :=
  (mod_measurable m).add ((show Measurable (fun _ : Space => (2:ℝ)) from measurable_const).smul
    (lifting (mod_measurable m)))

theorem integrable (i : Integrable g area) : Integrable (bound g) area :=
  (mod_integrable i).add ((integrable_lift (mod_integrable i)).smul (2:ℝ))

theorem section_pos (g : Space → ℝ) (x : Torus) : 0 ≤ total (modulus g) x :=
  integral_nonneg (fun _ => abs_nonneg _)

theorem nonneg (g : Space → ℝ) : 0 ≤ bound g := by
  intro z
  rw [bound,Pi.add_apply,Pi.smul_apply,smul_eq_mul,liftMark]
  exact add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num)
    (mul_nonneg (section_pos _ _) (Error.ind_pos _ _)))

theorem integral (i : Integrable g area) :
    (∫ z, bound g z ∂area) = 3 * ∫ z, |g z| ∂area := by
  have j := mod_integrable i
  simp only [bound,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [integral_add j ((integrable_lift j).const_mul 2),
    integral_const_mul,integral_lift j]
  unfold modulus
  ring

theorem transfer_abs (g : Space → ℝ) (n : ℕ) (z : Space) :
    |S n g z| ≤ S n (modulus g) z := by
  rw [formula,formula,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (125/169:ℝ)^n)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

theorem fibre_abs (g : Space → ℝ) (x : Torus) :
    |total g x| ≤ total (modulus g) x :=
  abs_integral_le_integral_abs

theorem threshold {z : Space} (h : Good z) :
    ∀ᶠ n in atTop, density (e z.1) z.2 ≤ 2 * S n (Hopf.ind ref) z := by
  by_cases p : 0 < density (e z.1) z.2
  · filter_upwards [(unit_limit h).eventually
      (lt_mem_nhds (half_lt_self p))] with n hn
    linarith
  exact Eventually.of_forall fun n => (not_lt.mp p).trans
    (mul_nonneg (by norm_num) (Error.positive n (Error.ind_pos _) z))

theorem estimate (g : Space → ℝ) {z : Space} (h : Good z) :
    ∀ᶠ n in atTop, |deviation g n z| ≤ S n (bound g) z := by
  filter_upwards [threshold h] with n hn
  rw [deviation,bound,map_add,Pi.add_apply,map_smul,Pi.smul_apply,smul_eq_mul,lift_exact]
  refine (abs_sub _ _).trans (add_le_add (transfer_abs _ _ _) ?_)
  rw [abs_mul,abs_of_nonneg (by exact ENNReal.toReal_nonneg :
    0 ≤ density (e z.1) z.2)]
  have a := mul_le_mul (fibre_abs g (turn z.1 n)) hn
    (by exact ENNReal.toReal_nonneg) (section_pos _ _)
  exact a.trans_eq (by ring)

end SliceOscillations.Transfer.Majorant
