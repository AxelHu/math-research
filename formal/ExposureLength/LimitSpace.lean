import ExposureLength.LimitObstruction

/-! Dual normals vanish on the entire generated face.
The dimension estimate therefore involves the face itself,
regardless of how many internal cuts describe the zero set. -/

noncomputable section
namespace TangentChains.LimitRank

open Reduction Deletion Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g h f : E →ₗ[ℝ] ℝ}
    {D : Submodule ℝ (E →ₗ[ℝ] ℝ)} {x : E}

def controlledNormals (K : Set E) (R : E → ℝ) :=
  (flatSpace K R).dualAnnihilator ⊓ bounded K R

theorem vanish_flat (hg : g ∈ DualFace K R) : flatSpace K R ≤ g.ker := by
  have hzero : Submodule.span ℝ (zeros K R) ≤ g.ker := Submodule.span_le.mpr
    fun x hx => LinearMap.mem_ker.mpr ((hg _ hx.1).2 hx.2)
  apply Submodule.span_le.mpr
  rintro y ⟨hy,x,hx,t,ht,he⟩
  have hv := LinearMap.mem_ker.mp (hzero he)
  rw [map_add,map_smul,smul_eq_mul] at hv
  refine LinearMap.mem_ker.mpr (le_antisymm (le_of_not_gt ?_) (hg _ hy).1)
  intro hpos
  exact (add_pos_of_nonneg_of_pos (hg _ hx).1 (mul_pos ht hpos)).ne' hv

theorem normal_perp (hg : g ∈ DualFace K R) :
    g ∈ (flatSpace K R).dualAnnihilator :=
  (Submodule.mem_dualAnnihilator _).mpr fun _ hx => LinearMap.mem_ker.mp (vanish_flat hg hx)

theorem in_controlledNormals (hg : g ∈ DualFace K R) (hle : ∀ y ∈ K, g y ≤ R y) :
    g ∈ controlledNormals K R := ⟨normal_perp hg,normal_bound hg hle⟩

variable [FiniteDimensional ℝ E]

theorem rank_cost (hr : ∀ x ∈ K, 0 ≤ R x) (hs : ¬Stable K R) :
    finrank ℝ (flatSpace K R) + (finrank ℝ (controlledNormals K R) + 2) ≤ finrank ℝ E := by
  have hd : Submodule.span ℝ (DualFace K R) ≤ (flatSpace K R).dualAnnihilator :=
    Submodule.span_le.mpr fun _ hg => normal_perp hg
  exact (Nat.add_le_add_left (codimension_two hr hs hd) _).trans
    (Subspace.finrank_add_finrank_dualAnnihilator_eq (flatSpace K R)).le

theorem rank_cost_face (hk : Length.Region K) (hr : ∀ x ∈ K, 0 ≤ R x)
    (hs : ¬Stable K R) :
    finrank ℝ (Submodule.span ℝ (generatedFace K (zeros K R))) +
      (finrank ℝ (controlledNormals K R) + 2) ≤ finrank ℝ E := by
  rw [← flat_eq hk]
  exact rank_cost hr hs

end TangentChains.LimitRank
