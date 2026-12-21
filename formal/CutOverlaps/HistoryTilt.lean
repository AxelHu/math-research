import CutOverlaps.HistoryCapital

/-! The exponential chord works for either sign of the tilt.
All predictions are normalised on the actual reference cell. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.History

open MeasureTheory Real Cells
variable {F : Type*} [MeasurableSpace F] [MeasurableSingletonClass F] [Fintype F]
    (Q : Measure F) [IsProbabilityMeasure Q] (D : ℕ → Cells F) (X : ℕ → F → ℝ)

theorem chord {x : ℝ} (nn : 0 ≤ x) (le : x ≤ 1) (v : ℝ) :
    exp (v*x) ≤ 1 + (exp v-1)*x := by
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ v)
    (sub_nonneg.mpr le) nn (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one,exp_zero] at h
  rw [mul_comm v]
  exact h.trans_eq (by ring)

def forecast (n : ℕ) (x : F) := Predict.mean Q ((D n).atPoint x) (X n)

def tilt (v : ℝ) (n : ℕ) (x : F) := v*X n x - (exp v-1)*forecast Q D X n x

theorem tilted (live : ∀ t x, 0 < Q.real ((D t).atPoint x))
    (unit : ∀ t x, 0 ≤ X t x ∧ X t x ≤ 1) (v : ℝ) :
    localBound Q D (tilt Q D X v) := by
  intro n x
  let U := (D n).atPoint x
  let V := (exp v-1)*forecast Q D X n x
  have eq : Set.EqOn (fun y => exp (tilt Q D X v n y))
      (fun y => exp (v*X n y) / exp V) U := by
    intro y hy
    simp only [tilt,exp_sub,V,forecast,(D n).stable hy]
  have h : (∫ y in U, exp (v*X n y) ∂Q) ≤ ∫ y in U, 1 + (exp v-1)*X n y ∂Q :=
    setIntegral_mono_on Integrable.of_finite Integrable.of_finite ((D n).meas x)
      fun y _ => chord (unit n y).1 (unit n y).2 v
  rw [setIntegral_congr_fun ((D n).meas _) eq,integral_div,div_le_iff₀ (exp_pos _)]
  refine h.trans ?_
  rw [integral_add Integrable.of_finite Integrable.of_finite,setIntegral_const,
    smul_eq_mul,mul_one,integral_const_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (add_one_le_exp V)
    (show 0 ≤ Q.real U from measureReal_nonneg))
  have ne : Q.real U ≠ 0 := (live n x).ne'
  change Q.real U + _ = Q.real U * ((exp v-1)*((∫ y in U, X n y ∂Q)/Q.real U)+1)
  field_simp
  ring

end CutOverlaps.Dictionary.History
