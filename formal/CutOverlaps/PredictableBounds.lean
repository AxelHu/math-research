import CutOverlaps.TiltedEntropy

noncomputable section

/-! Interpolation between the two endpoints of the
per-coordinate cost interval. -/

open MeasureTheory Real
namespace CutOverlaps.Dictionary.Predict

def slope := exp 1 - 1

theorem slope_nn : 0 ≤ slope := by
  unfold slope
  linarith only [add_one_le_exp 1]

theorem chord {x D : ℝ} (nn : 0 ≤ x) (le : x ≤ D) (hd : 0 < D) :
    exp (x/D) ≤ 1 + slope / D * x := by
  have p := div_nonneg nn hd.le
  have q := sub_nonneg.mpr ((div_le_one hd).mpr le)
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ)) q p (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one,exp_zero] at h
  refine h.trans_eq ?_
  unfold slope
  ring

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
    (Q : Measure Ω) [IsFiniteMeasure Q] (C : Set Ω)

theorem line (u : Ω → ℝ) {D : ℝ} (hd : 0 < D)
    (range : ∀ x ∈ C, 0 ≤ u x ∧ u x ≤ D) :
    (∫ x in C, exp (u x/D) ∂Q) ≤ Q.real C + slope/D * (∫ x in C, u x ∂Q) := by
  have core : (∫ x in C, exp (u x/D) ∂Q) ≤
      (∫ x in C, 1 + slope/D*u x ∂Q) :=
    setIntegral_mono_on Integrable.of_finite Integrable.of_finite
      (Set.toFinite C).measurableSet fun x hx => chord (range _ hx).1 (range _ hx).2 hd
  rw [integral_add Integrable.of_finite Integrable.of_finite,setIntegral_const,
    smul_eq_mul,mul_one,integral_const_mul] at core
  exact core

end CutOverlaps.Dictionary.Predict

/-! Normalise inside one event only when its mass is
positive. The division by the reference mass therefore
does not enter the global bound. -/

open MeasureTheory Real
namespace CutOverlaps.Dictionary.Predict

variable {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (C : Set Ω)

def mean (g : Ω → ℝ) := (∫ x in C, g x ∂Q) / Q.real C

theorem mean_mul (f g : Ω → ℝ) (apart : Narrow.apart Q C f g)
    (u v : ℝ → ℝ) :
    mean Q C (fun x => u (f x)*v (g x)) =
      mean Q C (fun x => u (f x)) * mean Q C (fun x => v (g x)) := by
  unfold mean
  rw [div_mul_div_comm,←apart u v]
  rcases eq_or_ne (Q.real C) 0 with e|e
  · simp [e]
  field_simp

theorem mean_nn (g : Ω → ℝ) (hg : ∀ x, 0 ≤ g x) : 0 ≤ mean Q C g :=
  div_nonneg (integral_nonneg hg) measureReal_nonneg

variable [MeasurableSingletonClass Ω] [Finite Ω] [IsFiniteMeasure Q]

theorem one (live : 0 < Q.real C) (u : Ω → ℝ) {D : ℝ} (hd : 0 < D)
    (range : ∀ x ∈ C, 0 ≤ u x ∧ u x ≤ D) :
    mean Q C (fun x => exp (u x/D)) ≤ exp (slope/D * mean Q C u) := by
  refine (div_le_div_of_nonneg_right (line Q C u hd range) live.le).trans ?_
  rw [add_div,div_self live.ne',mul_div_assoc,add_comm]
  exact add_one_le_exp _

end CutOverlaps.Dictionary.Predict

/-! Joint independence is used only to factor one
coordinate from a subsum of the other coordinates. -/

open MeasureTheory Real Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Predict

variable {Ω I : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (C : Set Ω)
    (F : I → Ω → ℝ)

def free := ∀ i (S : Finset I), i ∉ S →
    Narrow.apart Q C (F i) (fun x => ∑ j ∈ S, F j x)

variable [MeasurableSingletonClass Ω] [Finite Ω] [IsFiniteMeasure Q]

theorem section_mgf (live : 0 < Q.real C) {D : ℝ} (hd : 0 < D)
    (range : ∀ i, ∀ x ∈ C, 0 ≤ F i x ∧ F i x ≤ D)
    (ind : free Q C F) (S : Finset I) :
    mean Q C (fun x => exp ((∑ j ∈ S, F j x)/D)) ≤
      exp (slope/D * (∑ j ∈ S, mean Q C (F j))) := by
  induction S using Finset.induction_on with
  | empty => simp [mean,live.ne']
  | @insert i S hi ih =>
    simp only [sum_insert hi,add_div,exp_add,mul_add]
    rw [mean_mul Q C (F i) _ (ind i S hi) (fun u => exp (u/D)) (fun v => exp (v/D))]
    exact mul_le_mul (one Q C live (F i) hd (range i)) ih
      (mean_nn _ _ _ (fun _ => (exp_pos _).le)) (exp_pos _).le

end CutOverlaps.Dictionary.Predict

/-! A row with small expected cost can be charged in
the exponential moment even when the number of entries
in the row is large. -/

open MeasureTheory Real Finset
namespace CutOverlaps.Dictionary.Predict

variable {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
    (Q : Measure Ω) [IsFiniteMeasure Q] (C : Set Ω) (F : I → Ω → ℝ)

theorem row (S : Finset I) {D η : ℝ} (hd : 0 < D)
    (range : ∀ i, ∀ x ∈ C, 0 ≤ F i x ∧ F i x ≤ D)
    (ind : free Q C F)
    (small : ∑ j ∈ S, mean Q C (F j) ≤ η) :
    (∫ x in C, exp ((∑ i ∈ S, F i x)/D) ∂Q) ≤ Q.real C * exp (slope/D * η) := by
  rcases (measureReal_nonneg (μ := Q) (s := C)).eq_or_lt with e|live
  · have zero : Q C = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp e.symm
    rw [←e,zero_mul,setIntegral_measure_zero _ zero]
  rw [mul_comm]
  exact (div_le_iff₀ live).mp ((section_mgf Q C F live hd range ind S).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left small (div_nonneg slope_nn hd.le))))

end CutOverlaps.Dictionary.Predict
