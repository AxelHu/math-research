import ProductFibres.Normals
import Mathlib.Tactic

/-! A relatively open positive-dimensional affine patch cannot lie in a
smooth dual-normal image. The norming point for the midpoint is supplied
by the image itself, so no dual norm-attainment assumption is needed. -/
noncomputable section
namespace ProductFibres.NoOpenNormals
open Set Filter Topology
variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem affine_normal_image_no_open
    (L : P→L[ℝ] (V→L[ℝ] ℝ)) (b : V→L[ℝ] ℝ)
    (s : Set P) (hs : IsOpen s) (hNonempty : s.Nonempty)
    (hNormals : ∀ y∈s,∃ x : V, HasFDerivAt (fun z : V=>‖z‖) (L y+b) x ∧
      (∀ z, (L y+b) z≤‖z‖) ∧ (L y+b) x=‖x‖) :
    L=0 := by
  ext v z
  by_contra! hne
  obtain ⟨c,hc⟩ := hNonempty
  obtain ⟨r,hr,hrC⟩ := Metric.isOpen_iff.mp hs c hc
  let t := r/(2*(‖v‖+1))
  have ht : 0<t := div_pos hr (by positivity)
  have hNear : ‖t • v‖<r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.le]
    unfold t
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith only [hr,norm_nonneg v,mul_pos hr (show 0<‖v‖+1 by positivity)]
  have hPlus : c+t • v∈s := hrC (by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact hNear)
  have hMinus : c-t • v∈s := hrC (by
    rw [Metric.mem_ball,dist_eq_norm,show c-t • v-c=-(t • v) by abel,norm_neg]
    exact hNear)
  obtain ⟨x,hJ,_,hx⟩ := hNormals c hc
  obtain ⟨_,_,hφ,_⟩ := hNormals (c+t • v) hPlus
  obtain ⟨_,_,hψ,_⟩ := hNormals (c-t • v) hMinus
  have havg : ((L (c+t • v)+b) x+(L (c-t • v)+b) x)/2=‖x‖ := by
    rw [←hx]
    simp only [map_add,map_sub,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have hEq := congrArg (fun D : V→L[ℝ] ℝ=>D z) (dual_no_segment hJ hφ hψ havg)
  simp only [map_add,map_sub,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.zero_apply] at hEq hne
  exact hne (mul_left_cancel₀ ht.ne' (by linarith only [hEq,show t*(L v z)=t*(L v z) by rfl]))

#print axioms affine_normal_image_no_open
end ProductFibres.NoOpenNormals
