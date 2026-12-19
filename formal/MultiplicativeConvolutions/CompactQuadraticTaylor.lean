import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Group.Bounded
/-! Uniform first-order Taylor error near a compact subset of the analytic domain, in norm, without assuming convexity of the domain. -/
noncomputable section
namespace MultiplicativeConvolutions.CompactQuadraticTaylor
open Metric Set
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem compact_remainder {Ω K : Set X} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K⊆Ω)
    (F : X→Y) (hF : AnalyticOnNhd ℝ F Ω) :
    ∃ r M : ℝ,0<r ∧ 0≤M ∧ ∀ x∈K,∀ y,‖y-x‖≤r →
      ‖F y-F x-fderiv ℝ F x (y-x)‖≤M*‖y-x‖^2 := by
  obtain ⟨r,hr,hrΩ⟩:=hK.exists_cthickening_subset_open hΩ hKΩ
  have hD:=hF.fderiv_of_isOpen hΩ
  obtain ⟨L,hL⟩:=(hK.cthickening (r:=r)).exists_bound_of_continuousOn ((hD.fderiv_of_isOpen hΩ).continuousOn.mono hrΩ)
  let M:=max L 0
  have hM : 0≤M:=le_max_right _ _
  refine ⟨r,M,hr,hM,?_⟩
  intro x hx y hy
  let d:=‖y-x‖
  have hd : 0≤d:=norm_nonneg _
  have hsub : closedBall x d ⊆ cthickening r K:=(closedBall_subset_closedBall hy).trans (closedBall_subset_cthickening hx r)
  have hΩ' := hsub.trans hrΩ
  have hx' : x∈closedBall x d:=mem_closedBall_self hd
  have hy' : y∈closedBall x d:=by rw [mem_closedBall,dist_eq_norm]
  have hb (z) (hz : z∈closedBall x d) : ‖fderiv ℝ F z-fderiv ℝ F x‖≤M*d := by
    have H:= (convex_closedBall x d).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw=>(hD w (hΩ' hw)).differentiableAt) (fun w hw=>(hL w (hsub hw)).trans (le_max_left _ 0)) hx' hz
    exact H.trans (mul_le_mul_of_nonneg_left (by simpa only [mem_closedBall,dist_eq_norm] using hz) hM)
  have H:= (convex_closedBall x d).norm_image_sub_le_of_norm_fderiv_le' (fun z hz=>(hF z (hΩ' hz)).differentiableAt) hb hx' hy'
  simpa only [d,pow_two,mul_assoc] using H
end MultiplicativeConvolutions.CompactQuadraticTaylor
