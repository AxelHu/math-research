import ExposureLength.FloorDefect

/-! The number of independent bounded rows is controlled by the
codimension of the common kernel and the bounded normal space. -/

noncomputable section
namespace TangentChains.Minorants

open Reduction Deletion LimitRank Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g h f : E →ₗ[ℝ] ℝ}
    {D : Submodule ℝ (E →ₗ[ℝ] ℝ)} {x : E}

variable {P : Submodule ℝ E} [FiniteDimensional ℝ E]

theorem budget_dim (hp : (bounded K R).dualCoannihilator ≤ P) :
    finrank ℝ E + finrank ℝ (P ⊓ flatSpace K R : Submodule ℝ E) ≤
      finrank ℝ P + finrank ℝ (flatSpace K R) + finrank ℝ (controlledNormals K R) := by
  have he := Submodule.finrank_mono (residual_perp hp)
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (P ⊔ flatSpace K R)
  have hi := Submodule.finrank_sup_add_finrank_inf_eq P (flatSpace K R)
  omega

theorem controlled_le (K : Set E) (R : E → ℝ) :
    finrank ℝ (flatSpace K R) + finrank ℝ (controlledNormals K R) ≤ finrank ℝ E := by
  have he : controlledNormals K R ≤ (flatSpace K R).dualAnnihilator := inf_le_left
  exact (Nat.add_le_add_left (Submodule.finrank_mono he) _).trans
    (Subspace.finrank_add_finrank_dualAnnihilator_eq (flatSpace K R)).le

omit [FiniteDimensional ℝ E] in
theorem inside_section (hu : Submodule.span ℝ (zeros K R) ≤ P) :
    Submodule.span ℝ (zeros K R) ≤ P ⊓ flatSpace K R := by
  apply le_inf hu
  apply Submodule.span_le.mpr
  intro x hx
  exact Submodule.subset_span
    ⟨hx.1,x,hx.1,(1 : ℝ),one_pos,Submodule.add_mem _ (Submodule.subset_span hx)
      (Submodule.smul_mem _ _ (Submodule.subset_span hx))⟩

end TangentChains.Minorants
