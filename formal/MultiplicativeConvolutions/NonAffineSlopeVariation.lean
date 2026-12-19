import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Analytic.Uniqueness
/-! Non-affine analytic scalar observations have genuinely varying derivative in every neighbourhood of every point of their connected open interval. -/
noncomputable section
namespace MultiplicativeConvolutions.NonAffineSlopeVariation
open Set Filter Topology
def NonAffine (Ω : Set ℝ) (f : ℝ→ℝ) : Prop:=¬∃ a b : ℝ,Ω.EqOn f (fun z=>a*z+b)
theorem slope_varies {Ω : Set ℝ} (ho : IsOpen Ω) (hc : IsPreconnected Ω) {f : ℝ→ℝ} (hf : AnalyticOnNhd ℝ f Ω)
    (hn : NonAffine Ω f) {x : ℝ} (hx : x∈Ω) : ∃ᶠ y in 𝓝 x,deriv f y≠deriv f x:=by
  by_contra! h
  have he : EqOn (deriv f) (fun _=>deriv f x) Ω:=hf.deriv.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hx h
  let a:=deriv f x
  let b:=f x-a*x
  let g:=fun z : ℝ=>a*z+b
  have hg (z) : HasDerivAt g a z:=by simpa [g] using (((hasDerivAt_id z).const_mul a).add_const b)
  apply hn
  refine ⟨a,b,ho.eqOn_of_deriv_eq hc hf.differentiableOn (fun z _=>(hg z).differentiableAt.differentiableWithinAt)
    (fun z hz=>(he hz).trans (hg z).deriv.symm) hx ?_⟩
  dsimp [g,b]
  ring

variable {I : Type*} [DecidableEq I]
theorem vary_coordinate {Ω : I→Set ℝ} {φ : I→ℝ→ℝ} (ho : ∀ i,IsOpen (Ω i))
    (hc : ∀ i,IsPreconnected (Ω i)) (hf : ∀ i,AnalyticOnNhd ℝ (φ i) (Ω i)) (hn : ∀ i,NonAffine (Ω i) (φ i))
    {x : I→ℝ} (hx : ∀ i,x i∈Ω i) {P : (I→ℝ)→Prop} (hP : ∀ᶠ y in 𝓝 x,P y) (j : I) :
    ∃ z : ℝ,P (Function.update x j z) ∧ deriv (φ j) z≠deriv (φ j) (x j):=by
  have hcont : Continuous (fun z : ℝ=>Function.update x j z):=continuous_const.update _ continuous_id
  have he : Function.update x j (x j)=x:=Function.update_eq_self _ _
  have hPa : ∀ᶠ z in 𝓝 (x j),P (Function.update x j z):=hcont.continuousAt (by simpa only [he] using hP)
  obtain ⟨z,hz,hPz⟩:=((slope_varies (ho j) (hc j) (hf j) (hn j) (hx j)).and_eventually hPa).exists
  exact ⟨z,hPz,hz⟩
end MultiplicativeConvolutions.NonAffineSlopeVariation
