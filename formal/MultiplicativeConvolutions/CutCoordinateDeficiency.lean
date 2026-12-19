import MultiplicativeConvolutions.WeightedCriterion
import Mathlib.LinearAlgebra.Dimension.RankNullity
/-! For any subset of coordinate axes, the number of their lost orthogonal directions is at most the rank of the coordinate restriction on the complementary kernel plane. -/
noncomputable section
namespace MultiplicativeConvolutions.CutCoordinateDeficiency
open Set Module
open MultiplicativeConvolutions.WeightedCriterion MultiplicativeConvolutions.EuclideanKernelProjection
open scoped Classical
variable {I : Type*} [Fintype I]
def restriction (S : Finset I) : E I→ₗ[ℝ](S→ℝ):=LinearMap.pi (fun i=>(LinearMap.proj i.val).comp coords.toLinearMap)
def extension (S : Finset I) : (S→ℝ)→ₗ[ℝ]E I:=LinearMap.lsum ℝ (fun _ : S=>ℝ) ℝ
    (fun i=>LinearMap.toSpanSingleton ℝ (E I) (coordinate i.val))
theorem extend_eq (S : Finset I) (v : S→ℝ) : extension S v=∑ i,v i • coordinate i.val:=by simp [extension,LinearMap.lsum_apply,LinearMap.toSpanSingleton_apply]
theorem restrict_extend (S : Finset I) (v : S→ℝ) : restriction S (extension S v)=v:=by
  funext i
  change coords (extension S v) i.val=v i
  rw [extend_eq,map_sum,Finset.sum_apply]
  simp only [map_smul,coordinate,LinearEquiv.apply_symm_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne
    rw [Pi.single_eq_of_ne (fun e=>hne (Subtype.ext e.symm)),mul_zero]
  · simp
def output (V : Submodule ℝ (E I)) (S : Finset I) : (S→ℝ)→ₗ[ℝ]Vᗮ:=
  Vᗮ.orthogonalProjection.toLinearMap.comp (extension S)
theorem output_eq (V : Submodule ℝ (E I)) (S : Finset I) (v : S→ℝ) :
    output V S v=∑ i,v i • Vᗮ.orthogonalProjection (coordinate i.val):=by
  simp [output,extend_eq]
theorem deficiency (V : Submodule ℝ (E I)) (S : Finset I) :
    S.card≤finrank ℝ (output V S).range+finrank ℝ ((restriction S).domRestrict V).range:=by
  let T:=output V S
  let P:=(restriction S).domRestrict V
  have hk : T.ker≤P.range:=by
    intro v hv
    have he : extension S v∈V:=by
      have h' : Vᗮ.orthogonalProjection (extension S v)=0:=hv
      simpa only [Submodule.orthogonal_orthogonal] using (Submodule.orthogonalProjection_eq_zero_iff.mp h')
    exact ⟨⟨extension S v,he⟩,restrict_extend S v⟩
  have hd:=T.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_coe] at hd
  exact hd ▸ Nat.add_le_add_left (Submodule.finrank_mono hk) _
end MultiplicativeConvolutions.CutCoordinateDeficiency
