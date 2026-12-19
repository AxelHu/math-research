import ConditionalPowers.TorusCell
import ConditionalPowers.FourierSampling
import Mathlib.Tactic
noncomputable section
open Metric Set MeasureTheory
open scoped ContDiff
namespace ConditionalPowers.ParameterChartCutoff
variable {W J : Type*} [Fintype J] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]
omit [FiniteDimensional ℝ W] in
theorem ball_cell (b : OrthonormalBasis J ℝ W) :
    closedBall (0:W) (1/3:ℝ)⊆TorusCell.cell b (fun _=>-1/2) := by
  intro x hx i
  have hx' : ‖x‖≤1/3 := by simpa only [mem_closedBall,dist_zero_right] using hx
  have hi : ‖b.toBasis.equivFun x i‖≤‖x‖ := by
    change ‖b.toBasis.repr x i‖≤‖x‖
    rw [b.coe_toBasis_repr_apply,b.repr_apply_apply]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [b.orthonormal.norm_eq_one i,one_mul])
  rw [Real.norm_eq_abs] at hi
  obtain ⟨hl,hr⟩ := abs_le.mp hi
  exact ⟨by linarith,by linarith⟩

/-- A single smooth cutoff works for every bounded parameter law after
fixed rescaling. There is no regularity assumption on that law. -/
theorem cutoff (b : OrthonormalBasis J ℝ W) :
    ∃ χ : SchwartzMap W ℂ, HasCompactSupport (χ : W→ℂ) ∧
      tsupport (χ : W→ℂ)⊆closedBall 0 (1/3:ℝ) ∧
      tsupport (χ : W→ℂ)⊆TorusCell.cell b (fun _=>-1/2) ∧ ∀ x:W,‖x‖≤1/4 → χ x=1 := by
  let d : ContDiffBump (0:W) := {rIn:=1/4,rOut:=1/3,rIn_pos:=by norm_num,rIn_lt_rOut:=by norm_num}
  let f := fun x:W=>(d x:ℂ)
  have hf : HasCompactSupport f := d.hasCompactSupport.comp_left Complex.ofReal_zero
  let χ := hf.toSchwartzMap (Complex.ofRealCLM.contDiff.comp d.contDiff)
  have h : tsupport (χ : W→ℂ)⊆closedBall 0 (1/3:ℝ) := by
    have hc := tsupport_comp_subset (g:=fun x:ℝ=>(x:ℂ)) Complex.ofReal_zero (d : W→ℝ)
    exact hc.trans_eq d.tsupport_eq
  refine ⟨χ,hf,h,h.trans (ball_cell b),?_⟩
  intro x hx
  change (d x:ℂ)=1
  rw [d.one_of_mem_closedBall (by simpa only [mem_closedBall,dist_zero_right,d] using hx)]
  norm_num

omit [FiniteDimensional ℝ W] in
theorem rescale (C : ℝ) (hC : 0≤C) :
    ∃ a : ℝ,0<a ∧ ∀ u:W,‖u‖≤C → ‖a • u‖≤1/4 ∧ a⁻¹ • (a • u)=u := by
  let t := 4*(1+C)
  have ht : 0<t := by dsimp only [t];linarith
  refine ⟨t⁻¹,inv_pos.mpr ht,?_⟩
  intro u hu
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),inv_mul_eq_div]
  refine ⟨(div_le_iff₀ ht).mpr (by dsimp only [t];linarith),?_⟩
  rw [smul_smul,inv_mul_cancel₀ (inv_ne_zero ht.ne'),one_smul]
#print axioms cutoff
end ConditionalPowers.ParameterChartCutoff
