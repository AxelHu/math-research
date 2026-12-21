import ExposureLength.LimitDeletion

/-! After any family of two-sided bounded rows has been imposed
as equalities, the remaining space still contains two dimensions
transverse to the zero face. -/

noncomputable section
namespace TangentChains.LimitRank

open Reduction Deletion Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g h f : E →ₗ[ℝ] ℝ}
    {D : Submodule ℝ (E →ₗ[ℝ] ℝ)} {x : E}

variable {P : Submodule ℝ E} {ι : Type*} {F : ι → E →ₗ[ℝ] ℝ} {s : Finset ι}

theorem signed_row (hm : MaximumOn K F R) (hr : ∀ x ∈ K, 0 ≤ R x)
    {i : ι} (hb : boundedBy K R (-F i)) : F i ∈ bounded K R := by
  obtain ⟨c,hc,hb⟩ := hb
  refine ⟨1+c,add_nonneg one_pos.le hc,?_⟩
  intro x hx
  have he := hb _ hx
  rw [LinearMap.neg_apply] at he
  rw [abs_le,add_mul,one_mul]
  constructor
  · linarith only [he,hr x hx]
  exact ((hm _ hx).1 _).trans (le_add_of_nonneg_right (mul_nonneg hc (hr _ hx)))

theorem signed_kernel (hm : MaximumOn K F R) (hr : ∀ x ∈ K, 0 ≤ R x)
    (hs : ∀ i ∈ s, boundedBy K R (-F i)) :
    (bounded K R).dualCoannihilator ≤ jointKernel F s := by
  intro x hx
  exact joint_iff.mpr fun _ hi => (Submodule.mem_dualCoannihilator _).mp hx
    _ (signed_row hm hr (hs _ hi))

variable [FiniteDimensional ℝ E]

theorem residual_perp (hp : (bounded K R).dualCoannihilator ≤ P) :
    (P ⊔ flatSpace K R).dualAnnihilator ≤ controlledNormals K R := by
  have he := Submodule.dualAnnihilator_anti hp
  rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at he
  exact le_inf (Submodule.dualAnnihilator_anti le_sup_right)
    ((Submodule.dualAnnihilator_anti le_sup_left).trans he)

theorem residual_gap (hr : ∀ x ∈ K, 0 ≤ R x) (hs : ¬Stable K R)
    (hp : (bounded K R).dualCoannihilator ≤ P) :
    finrank ℝ (P ⊓ flatSpace K R : Submodule ℝ E) + 2 ≤ finrank ℝ P := by
  have he := Submodule.finrank_mono (residual_perp hp)
  have hc := (Nat.add_le_add_left (Nat.add_le_add_right he 2)
    (finrank ℝ (flatSpace K R))).trans (rank_cost hr hs)
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (P ⊔ flatSpace K R)
  have hi := Submodule.finrank_sup_add_finrank_inf_eq P (flatSpace K R)
  omega

end TangentChains.LimitRank
