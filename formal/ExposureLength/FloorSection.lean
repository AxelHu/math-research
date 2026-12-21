import ExposureLength.FloorDimensions

/-! Apply the active-cover count in the residual section. Only the
unbounded part of the original normal space can force the saving. -/

noncomputable section
namespace TangentChains.Minorants

open Reduction Deletion LimitRank Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g h f : E →ₗ[ℝ] ℝ}
    {D : Submodule ℝ (E →ₗ[ℝ] ℝ)} {x : E}

variable {P : Submodule ℝ E} {ι : Type*} {F : ι → E →ₗ[ℝ] ℝ}
variable [FiniteDimensional ℝ E] [Fintype ι]

theorem section_count (hk : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ x ∈ K, 0 ≤ R x)
    (hu : Submodule.span ℝ (zeros K R) ≤ P)
    (hh : h ∈ DualFace K R)
    (hres : deficit K R = 1 → ∃ x ∈ P, 0 < h x ∧ ∀ i, F i x ≤ 0) :
    ∃ s : Finset ι, s ⊆ live K F R ∧
      s.card + 2 * finrank ℝ (Submodule.span ℝ (zeros K R)) + deficit K R ≤
        finrank ℝ P + finrank ℝ (P ⊓ flatSpace K R : Submodule ℝ E) ∧
      ∀ x ∈ K, x ∈ P → (∀ i ∈ s, F i x ≤ 0) → x ∈ Submodule.span ℝ (zeros K R) := by
  have hP : Length.Region (P : Set E) := ⟨P.zero_mem,fun _ _ => P.add_mem,
    fun _ _ _ => P.smul_mem _⟩
  have hK := hP.restrict P.closed_of_finiteDimensional hk
  have hm' : MaximumOn (K ∩ (P : Set E)) F R := fun _ hx => hm _ hx.1
  have hh' : h ∈ DualFace (K ∩ (P : Set E)) R := fun _ hx => hh _ hx.1
  have hu' : Submodule.span ℝ (zeros (K ∩ (P : Set E)) R) ≤ P := by
    rw [section_zeros hu]
    exact hu
  obtain ⟨s,hact,hcard,hcov⟩ := active_count hK hm' (fun _ hx => hr _ hx.1)
    hu' hh' (deficit_le K R) hres
  have hb := Submodule.finrank_mono (section_space hu)
  unfold live at hact
  rw [section_zeros hu] at hact hcard hcov
  exact ⟨s,hact,hcard.trans (Nat.add_le_add_left hb _),fun _ hx hx' => hcov _ ⟨hx,hx'⟩ hx'⟩

end TangentChains.Minorants
