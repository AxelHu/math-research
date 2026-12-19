import MultiplicativeConvolutions.MaximalIncidenceTube
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Extending a real plane by a vector whose orthogonal complement has length
at least one. Bounds are homogeneous in the vector tested on the enlarged
plane, not just bounds on the generating vectors. -/
noncomputable section
namespace MultiplicativeConvolutions.TubePlaneExtension
open Set Module
open scoped Classical InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem tube_bound_iff (T : E→L[ℝ]E) (U : Submodule ℝ E) {s : ℝ} (hs : 0≤s) :
    ‖T.comp U.starProjection‖≤s ↔ ∀ u∈U,‖T u‖≤s*‖u‖ := by
  constructor
  · intro h u hu
    have hh := (T.comp U.starProjection).le_opNorm u
    rw [ContinuousLinearMap.comp_apply,U.starProjection_eq_self_iff.mpr hu] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  · intro h
    apply (T.comp U.starProjection).opNorm_le_bound hs
    intro u
    exact (h _ (U.starProjection_apply_mem u)).trans (mul_le_mul_of_nonneg_left (U.norm_starProjection_apply_le u) hs)

theorem extension_dimension (U : Submodule ℝ E) (y : E) (hy : 1≤‖Uᗮ.starProjection y‖) :
    finrank ℝ (U⊔Submodule.span ℝ {y} : Submodule ℝ E)=finrank ℝ U+1 := by
  have hyU : y∉U := by
    intro h
    rw [U.starProjection_orthogonal_apply_eq_zero h,norm_zero] at hy
    norm_num at hy
  have hy₀ : y≠0 := fun he=>hyU (he ▸ U.zero_mem)
  have h := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span ℝ {y})
  rw [(Submodule.disjoint_span_singleton_of_notMem hyU).eq_bot,finrank_bot,add_zero,finrank_span_singleton hy₀] at h
  exact h

theorem extension_bound (T : E→L[ℝ]E) (U : Submodule ℝ E) (y : E) {s t R : ℝ}
    (hs : 0≤s) (ht : 0≤t) (hR : 0≤R) (hU : ‖T.comp U.starProjection‖≤s)
    (hy : 1≤‖Uᗮ.starProjection y‖) (hTy : ‖T y‖≤t) (hyR : ‖y‖≤R) :
    ‖T.comp (U⊔Submodule.span ℝ {y}).starProjection‖≤s*(1+R)+t := by
  refine (tube_bound_iff T _ (by positivity)).mpr ?_
  intro w hw
  obtain ⟨v,hv,z,hz,hwz⟩ := Submodule.mem_sup.mp hw
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hn : Uᗮ.starProjection w=c • Uᗮ.starProjection y := by
    rw [←hwz,map_add,map_smul,U.starProjection_orthogonal_apply_eq_zero hv,zero_add]
  have hc : ‖c‖≤‖w‖ := calc
    ‖c‖ ≤ ‖c‖*‖Uᗮ.starProjection y‖ := le_mul_of_one_le_right (norm_nonneg _) hy
    _ = ‖Uᗮ.starProjection w‖ := by rw [hn,norm_smul]
    _ ≤ ‖w‖ := Uᗮ.norm_starProjection_apply_le w
  have hzR : ‖c • y‖≤‖w‖*R := by
    rw [norm_smul]
    exact mul_le_mul hc hyR (norm_nonneg _) (norm_nonneg _)
  have hvR : ‖v‖≤(1+R)*‖w‖ := by
    have he : v=w-c • y := eq_sub_of_add_eq hwz
    calc
      ‖v‖ ≤ ‖w‖+‖c • y‖ := he ▸ norm_sub_le _ _
      _ ≤ ‖w‖+‖w‖*R := add_le_add le_rfl hzR
      _ = _ := by ring
  calc
    ‖T w‖ = ‖T v+c • T y‖ := by rw [←hwz,map_add,map_smul]
    _ ≤ ‖T v‖+‖c • T y‖ := norm_add_le _ _
    _ ≤ s*((1+R)*‖w‖)+‖w‖*t := add_le_add
      (((tube_bound_iff T U hs).mp hU v hv).trans (mul_le_mul_of_nonneg_left hvR hs))
      (by rw [norm_smul];exact mul_le_mul hc hTy (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

end MultiplicativeConvolutions.TubePlaneExtension
