import ExposureLength.PriceLoss

/-! The retained inequalities give private witnesses in the
smaller subspace. The discarded inequalities remain nonpositive
through all subsequent pivot operations. -/

noncomputable section
namespace TangentChains.Deletion

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C : Set E} {S T : Finset ι} {U D W : Submodule ℝ E}
    {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ} {r : ℕ}
    {p i j : ι} {z : ι → E} {x : E}

def residual (C : Set E) (F : ι → E →ₗ[ℝ] ℝ) (S T : Finset ι) (p : ι) :=
  {x | x ∈ C ∧ F p x = 0 ∧ ∀ i ∈ S, i ∉ T → F i x ≤ 0}

theorem residual_ops (hC : PositiveOperations C) :
    PositiveOperations (residual C F S T p) := by
  constructor
  · rintro x y ⟨hx,hx',hx''⟩ ⟨hy,hy',hy''⟩ t ht
    refine ⟨hC.move hx hy ht,?_,fun i hi hn => ?_⟩
    · rw [map_add,map_smul,hx',hy',smul_zero,add_zero]
    rw [map_add,map_smul,smul_eq_mul]
    exact add_nonpos (hx'' i hi hn) (mul_nonpos_of_nonneg_of_nonpos ht (hy'' i hi hn))
  rintro x ⟨hx,hx',hx''⟩ t ht
  refine ⟨hC.scale hx ht,?_,fun i hi hn => ?_⟩
  · rw [map_smul,hx',smul_zero]
  rw [map_smul,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos ht.le (hx'' i hi hn)

theorem Budget.update (b : Budget C S U D W F h r) (hp : p ∈ S)
    (hz : ∀ j ∈ S, Private F S C j (z j)) :
    let T := remain S F p z
    Budget (residual C F S T p) T U (D ⊓ (F p).ker) (W ⊓ (F p).ker) F h r := by
  let T := remain S F p z
  have hT : T ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  have hz0 := b.vanish p hp
  refine ⟨residual_ops b.ops,fun x hx => ⟨b.inside x hx.1,LinearMap.mem_ker.mpr hx.2.1⟩,
    fun x hx => ⟨b.ud hx,LinearMap.mem_ker.mpr (hz0 _ hx)⟩,
    fun x hx => ⟨b.uw hx,LinearMap.mem_ker.mpr (hz0 _ hx)⟩,?_,
    fun x hx => b.positive _ hx.1,b.zero,fun i hi => b.vanish i (hT hi),?_,?_,b.slack,
    b.reserve_step (hz p hp) hp hT⟩
  · intro x hx y hy t ht hu
    exact ⟨b.hit _ hx.1 _ hy.1 _ ht hu,LinearMap.mem_ker.mpr hy.2.1⟩
  · intro x hx hx'
    apply b.kernel x hx.1
    intro i hi
    by_cases hit : i ∈ T
    · exact hx' i hit
    exact hx.2.2 i hi hit
  intro i hi
  obtain ⟨hmem,hpos⟩ := Finset.mem_filter.mp hi
  obtain ⟨hip,his⟩ := Finset.mem_erase.mp hmem
  have hv := hz p hp
  have hw := hz i his
  have hpx := hw.2.2 p hp hip.symm
  refine ⟨pivotMove F p (z p) (z i),⟨b.ops.move hw.1 hv.1 (pivotRate_nonneg hv hpx),
    pivotMove_zero hv _,?_⟩,hpos,?_⟩
  · intro j hj hj'
    exact pivotMove_le hv hpx hj (hw.2.2 _ hj (fun h => hj' (h.symm ▸ hi)))
  exact fun j hj hji => pivotMove_le hv hpx (hT hj) (hw.2.2 _ (hT hj) hji)

end TangentChains.Deletion
