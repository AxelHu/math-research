import MultiplicativeConvolutions.OriginalJointSquares
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The projective slope readout is analytic on both genuine half-spaces and its derivative has precisely the radial kernel, computed in ordinary coordinates. -/
noncomputable section
namespace MultiplicativeConvolutions.ProjectiveCharts
open Set Matrix Module
open MultiplicativeConvolutions.EuclideanKernelProjection MultiplicativeConvolutions.AnalyticActualDifferential
open scoped Classical
variable {q : ℕ}
abbrev X (q : ℕ):=Fin (q+1)→ℝ
abbrev Y (q : ℕ):=Fin q→ℝ
def chart (c x : X q) (j : Fin q):=(x j.succ-c j.succ)/(x 0-c 0)
def half (c : X q) (σ : ℝ) : Set (X q):={x | 0<σ*(x 0-c 0)}
theorem half_open (c : X q) (σ : ℝ) : IsOpen (half c σ):=
  isOpen_lt continuous_const (continuous_const.mul ((continuous_apply 0).sub continuous_const))
theorem half_connected (c : X q) (σ : ℝ) : IsPreconnected (half c σ):=by
  have h : Convex ℝ (half c σ):=by
    intro x hx y hy a b ha hb hab
    change 0<σ*(x 0-c 0) at hx
    change 0<σ*(y 0-c 0) at hy
    change 0<σ*(a*x 0+b*y 0-c 0)
    have ht : 0<a*(σ*(x 0-c 0))+b*(σ*(y 0-c 0)):=by
      rcases ha.eq_or_lt with he|hap
      · rw [←he] at hab ⊢;simp only [zero_add] at hab;rw [zero_mul,zero_add,hab,one_mul];exact hy
      · exact add_pos_of_pos_of_nonneg (mul_pos hap hx) (mul_nonneg hb hy.le)
    apply ht.trans_eq
    linear_combination -(σ*c 0)*hab
  exact h.isPreconnected
theorem chart_analytic (c : X q) (σ : ℝ) : AnalyticOnNhd ℝ (chart c) (half c σ):=by
  intro x hx
  apply analyticAt_pi_iff.mpr
  intro j
  let P (i : Fin (q+1)):=(ContinuousLinearMap.proj i : X q→L[ℝ]ℝ)
  exact (((P j.succ).analyticAt _).sub analyticAt_const).div (((P 0).analyticAt _).sub analyticAt_const)
    (right_ne_zero_of_mul (ne_of_gt hx))
theorem chart_derivative (c x v : X q) (hd : x 0-c 0≠0) (j : Fin q) :
    fderiv ℝ (chart c) x v j=((x 0-c 0)*v j.succ-(x j.succ-c j.succ)*v 0)/(x 0-c 0)^2:=by
  let P (i : Fin (q+1)):=(ContinuousLinearMap.proj i : X q→L[ℝ]ℝ)
  have hr (i : Fin (q+1)) : HasFDerivAt (fun z : X q=>z i-c i) (P i) x:= (P i).hasFDerivAt.sub_const _
  have hi := (hasDerivAt_inv hd).comp_hasFDerivAt x (hr 0)
  have h (k : Fin q):=(hr k.succ).mul hi
  let L (k : Fin q):=(x k.succ-c k.succ) • (-((x 0-c 0)^2)⁻¹ • P 0)+(x 0-c 0)⁻¹ • P k.succ
  have hF : HasFDerivAt (chart c) (ContinuousLinearMap.pi L) x:=by
    apply hasFDerivAt_pi.mpr
    intro k
    simpa only [chart,div_eq_mul_inv] using (show HasFDerivAt (fun z : X q=>(z k.succ-c k.succ)*(z 0-c 0)⁻¹) (L k) x from h k)
  rw [hF.fderiv]
  change L j v=_
  unfold L
  simp [P,smul_eq_mul]
  field_simp
  ring

theorem kernel_ray (c x v : X q) (hd : x 0-c 0≠0) (hv : fderiv ℝ (chart c) x v=0) :
    v=(v 0/(x 0-c 0)) • (x-c):=by
  funext j
  refine Fin.cases ?_ (fun i=>?_) j
  · change v 0=v 0/(x 0-c 0)*(x 0-c 0)
    rw [div_mul_cancel₀ _ hd]
  · have h:=congrFun hv i
    rw [chart_derivative _ _ _ hd] at h
    change _/(x 0-c 0)^2=0 at h
    have ht:=(div_eq_zero_iff.mp h).resolve_right (pow_ne_zero _ hd)
    change v i.succ=v 0/(x 0-c 0)*(x i.succ-c i.succ)
    field_simp
    linear_combination ht
end MultiplicativeConvolutions.ProjectiveCharts
