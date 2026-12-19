import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic

/-! Quadratic error on a small ball, uniform over a unit ball of
parameters. All regularity is imposed on the dual-valued map. -/
noncomputable section
namespace ResonantClocks.Sublevel
open MeasureTheory Filter Topology Real Metric

variable {X P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem quadratic {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {C : ℝ} (hC : 0 ≤ C) {U : Set X} (hc : Convex ℝ U)
    (hd : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hd' : ∀ x ∈ U, DifferentiableAt ℝ (fderiv ℝ f) x)
    (hb : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    ‖f y - f x - fderiv ℝ f x (y-x)‖ ≤ C * ‖y-x‖^2 := by
  let V := U ∩ closedBall x ‖y-x‖
  have hx' : x ∈ V := ⟨hx,mem_closedBall_self (norm_nonneg _)⟩
  have hy' : y ∈ V := ⟨hy,by rw [mem_closedBall,dist_eq_norm]⟩
  have hb' (z : X) (hz : z ∈ V) : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ C * ‖y-x‖ := by
    have hu := hc.norm_image_sub_le_of_norm_fderiv_le hd' hb hx hz.1
    apply le_trans hu
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hz.2) hC
  rw [sq,← mul_assoc]
  exact (hc.inter (convex_closedBall _ _)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => hd z hz.1) hb' hx' hy'

theorem ball_quadratic {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : X → Y} {a : X} (ha : AnalyticAt ℝ f a) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ AnalyticOnNhd ℝ f (closedBall a r) ∧
      ∀ x ∈ closedBall a r, ∀ y ∈ closedBall a r,
        ‖f y - f x - fderiv ℝ f x (y-x)‖ ≤ C * ‖y-x‖^2 := by
  let C := ‖fderiv ℝ (fderiv ℝ f) a‖ + 1
  have hC : 0 ≤ C := by unfold C; positivity
  have hb : ∀ᶠ x in 𝓝 a, ‖fderiv ℝ (fderiv ℝ f) x‖ < C :=
    ha.fderiv.fderiv.continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)
  obtain ⟨r,hr,hh⟩ := nhds_basis_closedBall.eventually_iff.mp (ha.eventually_analyticAt.and hb)
  have hA : AnalyticOnNhd ℝ f (closedBall a r) := fun x hx => (hh hx).1
  refine ⟨r,C,hr,hC,hA,?_⟩
  intro x hx y hy
  exact quadratic hC (convex_closedBall _ _) (fun z hz => (hA z hz).differentiableAt)
    (fun z hz => (hA z hz).fderiv.differentiableAt) (fun z hz => (hh hz).2.le) hx hy

theorem pair_bound {f : X → P →L[ℝ] ℝ} {p : P} (hp : ‖p‖ ≤ 1)
    {x y : X} {C u : ℝ} (hx : ‖f x p‖ ≤ u) (hy : ‖f y p‖ ≤ u)
    (he : ‖f y - f x - fderiv ℝ f x (y-x)‖ ≤ C * ‖y-x‖^2) :
    ‖fderiv ℝ f x (y-x) p‖ ≤ 2*u + C * ‖y-x‖^2 := by
  let L := f y - f x - fderiv ℝ f x (y-x)
  have hq : ‖L p‖ ≤ C * ‖y-x‖^2 :=
    (L.le_opNorm p).trans ((mul_le_of_le_one_right (norm_nonneg _) hp).trans he)
  have eq : fderiv ℝ f x (y-x) p = f y p - f x p - L p := by
    simp [L]
  rw [eq]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by
    rw [two_mul]; exact add_le_add hy hx)) hq)

end ResonantClocks.Sublevel
