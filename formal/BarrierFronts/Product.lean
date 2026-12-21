import BarrierFronts.Uniform
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The actual finite product event

No assumptions on densities or moments are needed for the
finite-width bound. Both endpoints of the interval are allowed.
-/

namespace BarrierFronts.Law

open MeasureTheory Set Real Filter
open scoped Classical

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (D : Law μ)

/-- The full trajectory, including its start and endpoint, must stay
in [0,W]. The head of a nonempty sequence is the next displacement. -/
def stays (W : ℝ) : (n : ℕ) → ℝ → (Fin n → Ω) → Prop
  | 0, x, _ => x ∈ Icc (0:ℝ) W
  | n+1, x, w => x ∈ Icc (0:ℝ) W ∧ stays W n (x + D.X (w 0)) (Fin.tail w)

theorem measurable_stays {A : Type*} [MeasurableSpace A] (W : ℝ) (n : ℕ)
    {x : A → ℝ} (hx : Measurable x) {w : A → Fin n → Ω}
    (hw : ∀ i, Measurable fun a ↦ w a i) :
    MeasurableSet {a | D.stays W n (x a) (w a)} := by
  induction n generalizing x with
  | zero => exact hx measurableSet_Icc
  | succ n ih =>
    exact (hx measurableSet_Icc).inter (ih (hx.add (D.measurable.comp (hw 0)))
      (w := fun a ↦ Fin.tail (w a)) (fun i ↦ hw i.succ))

abbrev product (μ : Measure Ω) (n : ℕ) :=
  Measure.pi (fun _ : Fin n ↦ μ)

def path (W : ℝ) (n : ℕ) (x : ℝ) :=
  {w : Fin n → Ω | D.stays W n x w}

variable [IsProbabilityMeasure μ]

theorem probability (W : ℝ) (n : ℕ) (x : ℝ) :
    (product μ n).real (D.path W n x) = (D.survival W n).f x := by
  have hm (m : ℕ) (y : ℝ) : MeasurableSet (D.path W m y) :=
    D.measurable_stays W m (w := id) (x := fun _ ↦ y) measurable_const
      (fun i ↦ measurable_pi_apply i)
  induction n generalizing x with
  | zero =>
    by_cases h : x ∈ Icc (0:ℝ) W <;> simp [path,stays,h,survival,initial]
  | succ n ih =>
    by_cases h : x ∈ Icc (0:ℝ) W
    · let f := (D.path W (n+1) x).indicator (1 : (Fin (n+1) → Ω) → ℝ)
      let g : Ω × (Fin n → Ω) → ℝ := fun z ↦
        (D.path W n (x+D.X z.1)).indicator (1 : (Fin n → Ω) → ℝ) z.2
      have hf : Integrable f (product μ (n+1)) :=
        (integrable_const (1:ℝ)).indicator (hm _ _)
      have hs := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ μ) 0).symm
      have hi := hs.integrable_comp_of_integrable hf
      have he := hs.integral_comp' f
      have heq (z : Ω × (Fin n → Ω)) :
          f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ Ω) 0).symm z) = g z := by
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.zero_succAbove, cast_eq,
          f,g,indicator,path,mem_setOf_eq,stays,h,true_and,Fin.cons_zero,
          Fin.tail_cons,Pi.one_apply]
      change Integrable (fun z ↦ f
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ Ω) 0).symm z))
        (μ.prod (product μ n)) at hi
      simp_rw [heq] at hi he
      have hin (ω : Ω) : (∫ w, g (ω,w) ∂product μ n) =
          (D.survival W n).f (x+D.X ω) := by
        exact (integral_indicator_one (hm n (x+D.X ω))).trans (ih (x+D.X ω))
      rw [← integral_indicator_one (hm (n+1) x)]
      calc
        _ = ∫ z, g z ∂μ.prod (product μ n) := he.symm
        _ = _ := by
          rw [integral_prod g hi]
          simp_rw [hin]
          simp only [survival,killed,if_pos h,average]
    · rw [(D.survival W (n+1)).outside x h]
      simp [path,stays,h]

/-- A finite, nonasymptotic upper bound at every starting position. -/
theorem probability_bound {W U : ℝ} (hw : 0 < W) (hu : 0 ≤ U) (n : ℕ) (x : ℝ) :
    ((product μ n).real (D.path W n x)) ^ 2 ≤
      (1-(π/(W+1+8*U))^2 *
        (D.moment U 0 * D.moment U 2 - D.moment U 1 ^ 2)) ^ n * (W+1) := by
  rw [D.probability]
  exact D.uniform_bound hw hu n x

end

end BarrierFronts.Law
