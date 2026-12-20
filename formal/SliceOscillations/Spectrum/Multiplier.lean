import SliceOscillations.Spectrum.Filters

/-! Fourier coefficients diagonalize translates and all complex
absolutely summable combinations of them. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.Multiplier

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Residual Filters

theorem char (n : ℤ) (x z : Torus) :
    fourier n (x+z) = fourier n x * fourier n z := by
  rw [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
  rfl

theorem swap (i n : ℤ) (x : Torus) : fourier n (i • x) = fourier i (n • x) := by
  rw [fourier_apply,fourier_apply,smul_comm]

theorem unit (n : ℤ) (x : Torus) : ‖fourier n x‖ = 1 := by
  rw [fourier_apply,Circle.norm_coe]

theorem translate (f : Torus → ℂ) (z : Torus) (n : ℤ) :
    fourierCoeff (fun x => f (x+z)) n = fourier n z * fourierCoeff f n := by
  have inv : fourier n z * fourier (-n) z = 1 := by
    rw [← fourier_add,add_neg_cancel,fourier_zero]
  let g := fun x => fourier (-n) x * f x
  change (∫ x, fourier (-n) x * f (x+z) ∂Residual.haar) = fourier n z * ∫ x, g x ∂Residual.haar
  rw [← integral_add_right_eq_self g z]
  refine Eq.trans ?_ (integral_const_mul (μ := Residual.haar) (fourier n z) (fun x => g (x+z)))
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change fourier (-n) x * f (x+z) = fourier n z * (fourier (-n) (x+z) * f (x+z))
  rw [char,← mul_assoc,mul_left_comm (fourier n z),inv,mul_one]

variable {ι : Type} [Countable ι] {f : Torus → ℂ} {w : ι → ℂ}

theorem terms (s : Signal f) (z : ι → Torus)
    (h : Summable (fun i => ‖w i‖)) (n : ℤ) :
    HasSum (fun i => w i * fourier n (z i) * fourierCoeff f n)
      (fourierCoeff (combine f z w) n) := by
  obtain ⟨B,_,b⟩ := s.bounded
  let F := fun i x => fourier (-n) x * (w i * f (x+z i))
  have m (i : ι) : Measurable (F i) := (fourier _).continuous.measurable.mul
    (measurable_const.mul (s.measurable.comp (measurable_id.add measurable_const)))
  have u (i : ι) (x : Torus) : ‖F i x‖ ≤ ‖w i‖ * B := by
    unfold F
    rw [norm_mul,unit,one_mul]
    exact majorant b z w x i
  have hs := hasSum_integral_of_dominated_convergence (μ := Residual.haar) (F := F)
    (f := fun x => fourier (-n) x * combine f z w x) (fun i _ => ‖w i‖*B)
    (fun i => (m i).aestronglyMeasurable) (fun i => ae_of_all _ (u i))
    (ae_of_all _ fun _ => h.mul_right B) (integrable_const _)
    (ae_of_all _ fun x => ((Filters.summable s z h x).of_norm.hasSum.mul_left (fourier (-n) x)))
  have eq (i : ι) : (∫ x, F i x ∂Residual.haar) = w i * fourier n (z i) * fourierCoeff f n := by
    change fourierCoeff (fun x => w i * f (x+z i)) n = _
    rw [fourierCoeff.const_mul,translate,mul_assoc]
  simp_rw [eq] at hs
  exact hs

theorem single (s : Signal f) (z : Torus) {d : ℤ → ℂ}
    (h : Summable (fun i => ‖d i‖)) (n : ℤ) :
    fourierCoeff (combine f (fun i : ℤ => i • z) d) n =
      (∑' i, d i * fourier i (n • z)) * fourierCoeff f n := by
  rw [← (terms s (fun i : ℤ => i • z) h n).tsum_eq,← tsum_mul_right]
  exact tsum_congr fun i => by rw [swap]

end SliceOscillations.Spectrum.Multiplier
