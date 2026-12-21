import TerminalDensity.Profile
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Integral

/-! One-scale addition estimates on the unit interval. -/

open MeasureTheory Set
noncomputable section
namespace TerminalDensity.LocalAdd

structure Band (P : ℝ → ℝ) : Prop extends Profile P where
  out : ∀ x ∉ Icc (0 : ℝ) 1, P x = 0

def mass (P : ℝ → ℝ) : ℝ := ∫ x, P x

def block (P : ℝ → ℝ) (u h : ℝ) : ℝ := ∫ x in u..u+h, P x

def cross (P Q : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x, P x * Q (x-t)

def triple (P Q T : ℝ → ℝ) : ℝ := ∫ x, ∫ y, P x * Q y * T (x+y)

def meet (P Q : ℝ → ℝ) (t x : ℝ) : ℝ := P x * Q (x-t)

def join (P Q : ℝ → ℝ) (t : ℝ) : ℝ → ℝ :=
  (Icc (0 : ℝ) 1).indicator (fun y => Q y + (1-Q y)*P (y+t))

theorem Band.int {P : ℝ → ℝ} (h : Band P) : Integrable P := by
  have hi : IntegrableOn P (Icc (0 : ℝ) 1) :=
    IntegrableOn.of_bound isCompact_Icc.measure_lt_top h.meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall h.bound)
  exact (integrableOn_iff_integrable_of_support_subset
    (fun x hx => by_contra fun h' => hx (h.out x h'))).mp hi

theorem Band.mass_eq {P : ℝ → ℝ} (h : Band P) :
    mass P = ∫ x in (0 : ℝ)..1, P x := by
  unfold mass
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => h.out x hx).symm

theorem Band.mass_le {P : ℝ → ℝ} (h : Band P) : mass P ≤ 1 := by
  rw [h.mass_eq]
  have ht := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one
    (h.ii _ _) (intervalIntegrable_const (c := (1 : ℝ))) (fun x _ => h.top x)
  simpa using ht

theorem Band.mass_nn {P : ℝ → ℝ} (h : Band P) : 0 ≤ mass P :=
  integral_nonneg h.nn

end TerminalDensity.LocalAdd
