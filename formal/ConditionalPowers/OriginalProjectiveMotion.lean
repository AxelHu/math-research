import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
noncomputable section
open Filter Set Metric
open scoped Topology
namespace ConditionalPowers.OriginalProjectiveMotion
variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]
/-- On an open pin patch with a genuinely multidirectional row range there is
a point where a nonzero row and one of its actual derivatives are independent.
The rank-two condition is not an analytic-nullity assumption. -/
theorem exists_transverse (D:Set X) (o:IsOpen D) (ne:D.Nonempty) (R:X→W)
    (d:∀ z∈D,DifferentiableAt ℝ R z)
    (broad:∀ B:Set X,IsOpen B → B.Nonempty → B⊆D → ∀ v:W,∃ x∈B,R x∉Submodule.span ℝ {v}):
    ∃ x∈D,R x≠0 ∧ ∃ u:X,fderiv ℝ R x u∉Submodule.span ℝ {R x}:=by
  classical
  obtain ⟨x,hx,nn⟩:=broad D o ne (Subset.rfl) 0
  have src:R x≠0:=by intro hz;apply nn;rw [hz];exact Submodule.zero_mem _
  obtain ⟨L,_,hL⟩:=exists_dual_vector ℝ (R x) (norm_ne_zero_iff.mpr src)
  let f:=fun z=>L (R z)
  have hf (z:X) (hz:z∈D):HasFDerivAt f (L.comp (fderiv ℝ R z)) z:=
    L.hasFDerivAt.comp z (d z hz).hasFDerivAt
  have fx:f x≠0:=hL.trans_ne (norm_ne_zero_iff.mpr src)
  have hs:D∩{z|f z≠0}∈𝓝 x:=inter_mem (o.mem_nhds hx) ((hf x hx).continuousAt.eventually_ne fx)
  obtain ⟨r,hr,small⟩:=Metric.mem_nhds_iff.mp hs
  let B:=ball x r
  have sub:B⊆D:=fun z hz=>(small hz).1
  have nz (z:X) (hz:z∈B):f z≠0:=(small hz).2
  let N:=fun z=>(f z)⁻¹ • R z
  by_contra! impossible
  have der (z:X) (hz:z∈B):HasFDerivAt N (0:X→L[ℝ]W) z:=by
    have fz:=nz z hz
    have rn:R z≠0:=fun he=>fz (by dsimp [f];rw [he,map_zero])
    have fr:=(hasFDerivAt_inv fz).comp z (hf z (sub hz))
    have hN:=fr.smul (d z (sub hz)).hasFDerivAt
    convert hN using 1
    ext u
    obtain ⟨c,eq'⟩:=Submodule.mem_span_singleton.mp (impossible z (sub hz) rn u)
    simp only [ContinuousLinearMap.zero_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,
      ←eq',map_smul,smul_eq_mul,smul_smul,←add_smul]
    change 0=(_ : ℝ) • R z
    have co : (f z)⁻¹*c + (c*f z)*(-(f z^2)⁻¹)=0 := by field_simp;ring
    change 0=((f z)⁻¹*c+(c*f z)*(-(f z^2)⁻¹)) • R z
    rw [co,zero_smul]
  obtain ⟨v,eqv⟩:=isOpen_ball.exists_is_const_of_fderiv_eq_zero (convex_ball x r).isPreconnected
    (fun z hz=>(der z hz).differentiableAt.differentiableWithinAt) (fun z hz=>(der z hz).fderiv)
  obtain ⟨y,hy,hn⟩:=broad B isOpen_ball ⟨x,mem_ball_self hr⟩ sub v
  apply hn; apply Submodule.mem_span_singleton.mpr
  refine ⟨f y,?_⟩;rw [←eqv y hy];dsimp [N];rw [smul_smul,mul_inv_cancel₀ (nz y hy),one_smul]
#print axioms exists_transverse
end ConditionalPowers.OriginalProjectiveMotion
