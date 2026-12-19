import ProductFibres.PinSphere
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Constructions

/-! The exact radial patch used in the Euclidean sharpness construction
extends to a real-analytic map on the entire parameter space. -/
namespace ProductFibres.AnalyticPatch

open ProductFibres.PinSphere
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem analyticAt_norm_sq (u : E) : AnalyticAt ℝ (fun v : E => ‖v‖^2) u := by
  have H : AnalyticAt ℝ (fun v : E => inner ℝ v v) u :=
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).analyticAt_bilinear (u,u)).comp₂
      analyticAt_id analyticAt_id
  simpa only [real_inner_self_eq_norm_sq] using H

/-- The denominator in the rational sphere parametrization is
strictly positive everywhere. -/
theorem analyticAt_chart (e u : E) : AnalyticAt ℝ (chart e) u := by
  have hq := analyticAt_norm_sq u
  have hOne : AnalyticAt ℝ (fun _ : E => (1:ℝ)) u := analyticAt_const
  have hDen := hOne.add hq
  have hInv := hDen.inv (show 1+‖u‖^2 ≠ 0 by positivity)
  have hLeft : AnalyticAt ℝ (fun v : E => (2:ℝ) • v) u :=
    (analyticAt_id : AnalyticAt ℝ (id : E → E) u).const_smul
  have hRight := (hOne.sub hq).fun_smul (analyticAt_const : AnalyticAt ℝ (fun _ : E => e) u)
  exact hInv.fun_smul (hLeft.add hRight)

/-- Taking an actual continuous linear coordinate embedding does not
require an additional analyticity assumption on the parametrization. -/
theorem analyticAt_radial_chart (e : E) (L : F →L[ℝ] E) (z : ℝ × F) :
    AnalyticAt ℝ (fun w : ℝ × F => w.1 • chart e (L w.2)) z := by
  have h : AnalyticAt ℝ (fun w : ℝ × F => chart e (L w.2)) z :=
    ((analyticAt_chart e (L z.2)).comp (L.analyticAt z.2)).comp analyticAt_snd
  exact analyticAt_fst.fun_smul h

end ProductFibres.AnalyticPatch
