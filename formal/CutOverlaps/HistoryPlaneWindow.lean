import CutOverlaps.HistoryPlaneResidue
import CutOverlaps.HistoryComplexGrouping

/-! Localization of a nonconstant twist at an accessible point.
The complex phase of the logarithm is fixed at that point before
the outer word is chosen. -/
noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Plane
open Components TestGeometry

variable {A : Type*} {f : A → ℂ → ℂ} {Δ K : Set ℂ}
    {F G H : ℂ → ℂ} {o z μ x y : ℂ} {m n l k : ℕ}

theorem linear_window (an : AnalyticAt ℂ F o) {ε : ℝ} (he : 0 < ε) :
    ∃ U ∈ 𝓝 o, AnalyticOnNhd ℂ F U ∧
      ∀ x ∈ U, ∀ y ∈ U, ‖F x - F y - (x-y)*deriv F o‖ ≤ ε * dist x y := by
  have close := an.deriv.continuousAt.tendsto.eventually (ball_mem_nhds _ he)
  obtain ⟨r,hr,good⟩ := Metric.mem_nhds_iff.mp (an.eventually_analyticAt.and close)
  refine ⟨ball o r,ball_mem_nhds _ hr,fun _ hz => (good hz).1,?_⟩
  let G := fun x => F x - x*deriv F o
  have rule (x : ℂ) (hx : x ∈ ball o r) : HasDerivAt G (deriv F x - deriv F o) x := by
    have h := (good hx).1.differentiableAt.hasDerivAt.sub ((hasDerivAt_id' x).mul_const (deriv F o))
    rwa [one_mul] at h
  have bound (x : ℂ) (hx : x ∈ ball o r) : ‖deriv G x‖ ≤ ε := by
    rw [(rule x hx).deriv,← dist_eq_norm]
    exact (mem_ball.mp (good hx).2).le
  intro x hx y hy
  have estimate := (convex_ball o r).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (rule z hz).differentiableAt) bound hy hx
  rw [show F x - F y - (x-y)*deriv F o = G x - G y by unfold G; ring,dist_eq_norm]
  exact estimate

namespace Reference
open Function

variable [Nonempty A] (c : Reference f K Δ)

def main (j : A) (p z : ℂ) :=
  localLog (twist c.H (f j)) p z + Complex.log (twist c.H (f j) p / c.multiplier)

omit [Nonempty A] in
theorem main_exp (j : A) {p : ℂ} (hp : p ∈ Δ) (hz : z ∈ Δ) :
    Complex.exp (c.main j p z) = twist c.H (f j) z / c.multiplier := by
  have nz {u : ℂ} (hu : u ∈ Δ) := twist_ne c.family c.coord.toConformalMap j hu
  rw [main,Complex.exp_add,localLog_exp (nz hz) (nz hp),
    Complex.exp_log (div_ne_zero (nz hp) c.nz),div_mul_div_cancel₀ (nz hp)]

omit [Nonempty A] in
theorem main_regular (j : A) {p : ℂ} (hp : p ∈ Δ)
    (diff : deriv (twist c.H (f j)) p ≠ 0) :
    AnalyticAt ℂ (c.main j p) p ∧ deriv (c.main j p) p ≠ 0 := by
  have an := twist_hol c.family c.coord.toConformalMap j p hp
  have nz := twist_ne c.family c.coord.toConformalMap j hp
  exact ⟨(localLog_at an nz).add analyticAt_const,
    by unfold main; rw [deriv_add_const]; exact localLog_deriv an nz diff⟩

include c in
theorem word_analytic (W : Word A m) : AnalyticOnNhd ℂ (product f W) Δ := by
  rw [product_word]
  exact c.family.hol _

theorem focus_word (nonlinear : ¬ HolomorphicOverlaps.AffineIn Δ f) :
    ∃ j, j ≠ c.i ∧ ∃ k : ℕ, ∃ V : Word A k,
      deriv (twist c.H (f j)) (product f V c.o) ≠ 0 := by
  obtain ⟨a,move⟩ := c.family.moves c.o c.coord.center
  obtain ⟨j,n,diff⟩ := focus c.family c.coord.toConformalMap c.coord.center c.fixed nonlinear move
  let V : Word A (n+1) := Fin.append (fun _ : Fin n => c.i) (fun _ : Fin 1 => a)
  have hit : deriv (twist c.H (f j)) (product f V c.o) ≠ 0 := by
    unfold V
    rwa [product_append,product_repeat,product_one,comp_apply]
  refine ⟨j,?_,n+1,V,hit⟩
  intro eq
  subst j
  have point := c.sub (Curve.forward c.d V c.mem)
  have constant : twist c.H (f c.i) =ᶠ[𝓝 (product f V c.o)] fun _ => c.multiplier :=
    (c.family.op.eventually_mem point).mono fun _ hz => c.linear hz
  exact hit (constant.deriv_eq.trans (deriv_const _ _))

theorem aim (V : Word A k) {U : Set ℂ} (near : U ∈ 𝓝 (product f V c.o)) :
    ∃ l, ∃ T : Word A l, MapsTo (product f T) K U := by
  have into := (c.word_analytic V _ c.coord.center).continuousAt.preimage_mem_nhds near
  obtain ⟨n,hn⟩ := (c.center_shrink into).exists
  refine ⟨k+n,Fin.append V (fun _ : Fin n => c.i),?_⟩
  rw [product_append,product_repeat]
  exact fun _ hx => (hn hx).2

end Reference

end CutOverlaps.History.Plane
