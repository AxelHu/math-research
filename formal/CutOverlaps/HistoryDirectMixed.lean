import Mathlib.Analysis.RCLike.Basic
import CutOverlaps.HistoryDirectObservation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Scalar extension of #246, DirectMixed. -/

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace CutOverlaps.History.Direct

variable {𝕜 : Type*} [RCLike 𝕜]

section Direction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f : E → 𝕜} {z : E}

/-- The directional derivative of a scalar function. -/
def direction (v : E) (f : E → 𝕜) (z : E) : 𝕜 := fderiv 𝕜 f z v

theorem direction_analyticAt (v : E) (ha : AnalyticAt 𝕜 f z) :
    AnalyticAt 𝕜 (direction v f) z :=
  (((ContinuousLinearMap.apply 𝕜 𝕜) v).analyticAt _).comp ha.fderiv

private theorem direction_deriv (v w : E) (ha : AnalyticAt 𝕜 f z) :
    fderiv 𝕜 (direction v f) z w = fderiv 𝕜 (fderiv 𝕜 f) z w v := by
  have h := (((ContinuousLinearMap.apply 𝕜 𝕜) v).hasFDerivAt.comp z
    ha.fderiv.differentiableAt.hasFDerivAt).fderiv
  exact congrArg (fun T : E →L[𝕜] 𝕜 => T w) h

theorem direction_commute (u v : E) (ha : AnalyticAt 𝕜 f z) :
    direction u (direction v f) z = direction v (direction u f) z := by
  change fderiv 𝕜 (direction v f) z u = fderiv 𝕜 (direction u f) z v
  rw [direction_deriv _ _ ha, direction_deriv _ _ ha]
  exact ha.contDiffAt.isSymmSndFDerivAt_of_omega.eq u v

end Direction

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {Ψ : 𝕜 × P → 𝕜} {z : 𝕜 × P}

/-- Spatial jets as joint functions of the base point and the parameters. -/
def directJet : ℕ → (𝕜 × P → 𝕜) → 𝕜 × P → 𝕜
  | 0, f => f
  | j + 1, f => direction (1, 0) (directJet j f)

theorem directJet_analyticAt (ha : AnalyticAt 𝕜 Ψ z) (j : ℕ) :
    AnalyticAt 𝕜 (directJet j Ψ) z := by
  induction j with
  | zero => exact ha
  | succ j ih => exact direction_analyticAt _ ih

theorem direction_jet (u : P) (ha : AnalyticAt 𝕜 Ψ z) (j : ℕ) :
    direction (0, u) (directJet j Ψ) z = directJet j (direction (0, u) Ψ) z := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [directJet, directJet, direction_commute _ _ (directJet_analyticAt ha j)]
    have h : direction (0, u) (directJet j Ψ) =ᶠ[𝓝 z] directJet j (direction (0, u) Ψ) :=
      ha.eventually_analyticAt.mono fun _ hy => ih hy
    exact congrArg (fun T : (𝕜 × P) →L[𝕜] 𝕜 => T (1, 0)) (h.fderiv_eq (𝕜 := 𝕜))

theorem directJet_eq {x : 𝕜} {p : P} (ha : AnalyticAt 𝕜 Ψ (x, p)) (j : ℕ) :
    directJet j Ψ (x, p) = iteratedDeriv j (fun t => Ψ (t, p)) x := by
  induction j generalizing x with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have he : (fun y => directJet j Ψ (y, p)) =ᶠ[𝓝 x] iteratedDeriv j (fun t => Ψ (t, p)) :=
      (((continuous_id.prodMk continuous_const).tendsto x).eventually
        ha.eventually_analyticAt).mono fun _ hy => ih hy
    have hd := ((directJet_analyticAt ha j).differentiableAt.hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left x p)).hasDerivAt.deriv
    exact hd.symm.trans he.deriv_eq

end CutOverlaps.History.Direct
