import ConditionalPowers.Rows
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic
noncomputable section
open Set Function Filter
open scoped Topology RealInnerProductSpace
namespace ConditionalPowers.OriginalStarSpan
variable {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
/-- An affine-spanning test, not just linear spanning: the differences
of the rows on any one patch span the actual dual row space of J. -/
theorem span {Z:Type*} (A:Set Z) (J:X→L[ℝ]Y) (R:Z→Module.Dual ℝ X)
    (factor:∀ z∈A,∀ w,J w=0 → R z w=0)
    (varies:∀ w,J w≠0 → ∃ z∈A,∃ z'∈A,R z w≠R z' w):
    Submodule.span ℝ {f|∃ z∈A,∃ z'∈A,f=R z-R z'}=J.toLinearMap.dualMap.range:=by
  let S:Set (Module.Dual ℝ X):={f|∃ z∈A,∃ z'∈A,f=R z-R z'}
  have eq:(Submodule.span ℝ S).dualCoannihilator=J.ker:=by
    ext w
    change w∈((Submodule.span ℝ S).dualCoannihilator:Set X) ↔ J w=0
    rw [Submodule.coe_dualCoannihilator_span]
    constructor
    · intro h;by_contra hn
      obtain ⟨z,hz,z',hz',hneq⟩:=varies w hn
      exact hneq (sub_eq_zero.mp (h _ (show R z-R z'∈S from ⟨z,hz,z',hz',rfl⟩)))
    · intro h f hf;obtain ⟨z,hz,z',hz',rfl⟩:=hf
      change R z w-R z' w=0;rw [factor z hz w h,factor z' hz' w h,sub_zero]
  change Submodule.span ℝ S=_
  rw [←Subspace.dualCoannihilator_dualAnnihilator_eq (W:=Submodule.span ℝ S),eq,LinearMap.range_dualMap_eq_dualAnnihilator_ker]
omit [FiniteDimensional ℝ X] in
/-- On every open pin patch the scalar dot row is nonconstant on
every source vector with nonzero image under dG at the central point. -/
theorem dot_nonconstant (G:X→Y) {U:Set X} (o:IsOpen U) (con:IsPreconnected U)
    (an:AnalyticOnNhd ℝ G U) {x z:X} (hx:x∈U) (hz:z∈U) (w:X) (hn:fderiv ℝ G x w≠0) (c:ℝ):
    ¬∀ᶠ p in 𝓝 z,⟪fderiv ℝ G x w,G p⟫=c:=by
  let v:=fderiv ℝ G x w
  let l:=innerSL ℝ v
  let f:=l ∘ G
  intro h
  have an':AnalyticOnNhd ℝ f U:=fun p hp=>(l.analyticAt _).comp (an p hp)
  have eq:EqOn f (fun _=>c) U:=an'.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const con hz h
  have loc:f=ᶠ[𝓝 x] fun _=>c:=Filter.mem_of_superset (o.mem_nhds hx) (fun p hp=>eq hp)
  have ders:HasFDerivAt f (l.comp (fderiv ℝ G x)) x:=l.hasFDerivAt.comp x (an x hx).differentiableAt.hasFDerivAt
  have e:l.comp (fderiv ℝ G x)=0:=ders.unique ((hasFDerivAt_const c x).congr_of_eventuallyEq loc)
  have hv:⟪v,v⟫=0:=congrArg (fun f:X→L[ℝ]ℝ=>f w) e
  exact hn (by simpa only [inner_self_eq_zero] using hv)
/-- A germ nonconstancy statement implies the pair witness needed by
affine spanning, on each given nonempty open pin patch separately. -/
theorem patch {Z:Type*} [TopologicalSpace Z] (A:Set Z) (o:IsOpen A) (hA:A.Nonempty)
    (R:Z→ℝ) (h:∀ z∈A,∀ c:ℝ,¬∀ᶠ p in 𝓝 z,R p=c):
    ∃ z∈A,∃ z'∈A,R z≠R z':=by
  obtain ⟨z,hz⟩:=hA
  by_contra! no
  exact h z hz (R z) (Filter.mem_of_superset (o.mem_nhds hz) (fun p hp=>(no z hz p hp).symm))
#print axioms span
#print axioms dot_nonconstant
#print axioms patch
end ConditionalPowers.OriginalStarSpan
