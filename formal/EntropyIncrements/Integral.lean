import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integration of real continuous functions on finite time intervals
-/

open MeasureTheory
noncomputable section

namespace EntropyIncrements

abbrev Curve := C(ℝ, ℝ)

def area (a b : ℝ) : Curve →ₗ[ℝ] ℝ where
  toFun u := ∫ t in a..b, u t
  map_add' u v := by
    exact intervalIntegral.integral_add (u.continuous.intervalIntegrable _ _)
      (v.continuous.intervalIntegrable _ _)
  map_smul' r u := by
    exact intervalIntegral.integral_const_mul r u

def advance (d : ℝ) (u : Curve) : Curve :=
  ⟨fun t => u (t+d),u.continuous.comp (continuous_id.add continuous_const)⟩

def accumulate (u : Curve) (a : ℝ) : Curve :=
  ⟨fun t => area a t u, by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (intervalIntegral.integral_hasDerivAt_right
      (u.continuous.intervalIntegrable (μ := volume) a t)
      (u.continuous.stronglyMeasurable.stronglyMeasurableAtFilter)
      u.continuous.continuousAt).continuousAt⟩

variable {a b c d : ℝ} {u v : Curve}

@[simp] theorem advance_apply (d : ℝ) (u : Curve) (t : ℝ) : advance d u t = u (t+d) := rfl

@[simp] theorem accumulate_apply (u : Curve) (a t : ℝ) : accumulate u a t = area a t u := rfl

theorem area_deriv (u : Curve) (a t : ℝ) :
    HasDerivAt (fun x => area a x u) (u t) t :=
  intervalIntegral.integral_hasDerivAt_right (u.continuous.intervalIntegrable a t)
    (u.continuous.stronglyMeasurable.stronglyMeasurableAtFilter)
    u.continuous.continuousAt

theorem area_eval {F : ℝ → ℝ} (h : ∀ t, HasDerivAt F (u t) t) (a b : ℝ) :
    area a b u = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    (u.continuous.intervalIntegrable a b)

theorem area_nonneg (hab : a ≤ b) (hu : ∀ t, 0 ≤ u t) : 0 ≤ area a b u :=
  intervalIntegral.integral_nonneg hab (fun t _ => hu t)

theorem area_mono (hab : a ≤ b) (huv : ∀ t ∈ Set.Icc a b, u t ≤ v t) :
    area a b u ≤ area a b v :=
  intervalIntegral.integral_mono_on hab (u.continuous.intervalIntegrable a b)
    (v.continuous.intervalIntegrable a b) huv

theorem area_split (u : Curve) (a b c : ℝ) :
    area a b u + area b c u = area a c u :=
  intervalIntegral.integral_add_adjacent_intervals
    (u.continuous.intervalIntegrable a b) (u.continuous.intervalIntegrable b c)

theorem area_sub (u : Curve) (a b c : ℝ) :
    area a c u - area a b u = area b c u :=
  sub_eq_iff_eq_add'.mpr (area_split u a b c).symm

theorem area_shift (u : Curve) (a b d : ℝ) :
    area a b (advance d u) = area (a+d) (b+d) u :=
  intervalIntegral.integral_comp_add_right u d

theorem area_right (hab : a ≤ b) (hu : ∀ t, 0 ≤ u t) (c : ℝ) :
    area c a u ≤ area c b u :=
  sub_nonneg.mp ((area_sub u c a b).symm ▸ area_nonneg hab hu)

theorem area_window (u : Curve) (a b d : ℝ) :
    area a b (advance d u) - area a b u = area b (b+d) u - area a (a+d) u := by
  rw [area_shift]
  linarith only [area_split u a b (b+d),area_split u a (a+d) (b+d)]

@[simp] theorem area_one (a b : ℝ) : area a b 1 = b-a := by
  exact area_eval (u := 1) (hasDerivAt_id' (𝕜 := ℝ)) a b

end EntropyIncrements
