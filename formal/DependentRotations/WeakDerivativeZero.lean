import DependentRotations.WeakCharacter
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# A differentiable invariant vanishes to first order on the tangent span
-/

noncomputable section
namespace DependentRotations.Mixing
open Filter Topology

variable {V W I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {g : I → V} {F : V → W} {L : V →L[ℝ] W}

theorem derivative_zero_direction (hf : HasFDerivAt F L 0)
    (hg : ∀ i, F (g i) = F 0) {X : V} (hX : X ∈ limitDirections g) :
    L X = 0 := by
  obtain ⟨u,_,hu,hv⟩ := limitDirection_seq hX
  have ht : Tendsto (fun n => g (u n)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hu
  have he := (hasFDerivAt_iff_tendsto.mp hf).comp ht
  have hh := ((L.continuous.tendsto X).comp hv).norm
  apply norm_eq_zero.mp
  apply tendsto_nhds_unique hh
  simpa only [Function.comp_def,unitDirection,map_smul,norm_smul,norm_inv,Real.norm_eq_abs,
    abs_norm,sub_zero,hg,sub_self,zero_sub,norm_neg] using he

theorem derivative_zero_span (hf : HasFDerivAt F L 0)
    (hg : ∀ i, F (g i) = F 0) {X : V}
    (hX : X ∈ Submodule.span ℝ (limitDirections g)) :
    L X = 0 := by
  have h : Submodule.span ℝ (limitDirections g) ≤ LinearMap.ker L.toLinearMap :=
    Submodule.span_le.mpr (fun _ hY => derivative_zero_direction hf hg hY)
  exact h hX

end DependentRotations.Mixing
