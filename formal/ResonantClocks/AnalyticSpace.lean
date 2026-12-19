import ResonantClocks.SlopeTaylor
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Constructions

/-! Convert a finite-dimensional space of analytic functions with any
chosen norm into a single analytic function with values in its dual. -/
noncomputable section
namespace ResonantClocks.Sublevel
open MeasureTheory Filter Topology Real Metric

variable {X P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup P] [NormedSpace ℝ P]

variable [FiniteDimensional ℝ P]

def evaluation (F : P →ₗ[ℝ] (X → ℝ)) (y : X) : P →L[ℝ] ℝ :=
  ((LinearMap.proj y).comp F).toContinuousLinearMap

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem evaluation_apply (F : P →ₗ[ℝ] (X → ℝ)) (y : X) (p : P) :
    evaluation F y p = F p y := rfl

theorem evaluation_analytic {F : P →ₗ[ℝ] (X → ℝ)} {Ω : Set X}
    (hF : ∀ p, AnalyticOnNhd ℝ (F p) Ω) :
    AnalyticOnNhd ℝ (evaluation F) Ω := by
  let b := Module.finBasis ℝ P
  have he : evaluation F = fun y => ∑ i, F (b i) y • (b.coord i).toContinuousLinearMap := by
    funext y
    apply ContinuousLinearMap.ext
    intro p
    rw [evaluation_apply,ContinuousLinearMap.sum_apply]
    have hb := congrFun (congrArg F (b.sum_repr p)) y
    rw [map_sum,Finset.sum_apply] at hb
    simp only [map_smul,Pi.smul_apply,smul_eq_mul] at hb
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply]
    exact hb.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  rw [he]
  intro y hy
  apply Finset.analyticAt_fun_sum
  intro i _
  exact (hF (b i) y hy).smul analyticAt_const

end ResonantClocks.Sublevel
