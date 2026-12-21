import ExposureLength.LimitKernel

/-! Reuse the deletion count on the section inside a common
kernel. The zero set is unchanged, and the new minimal face
is contained in the old face intersected with the kernel. -/

noncomputable section
namespace TangentChains.LimitRank

open Reduction Deletion Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g h f : E →ₗ[ℝ] ℝ}
    {D : Submodule ℝ (E →ₗ[ℝ] ℝ)} {x : E}

variable {P : Submodule ℝ E} {ι : Type*} {F : ι → E →ₗ[ℝ] ℝ}

theorem section_zeros (hu : Submodule.span ℝ (zeros K R) ≤ P) :
    zeros (K ∩ (P : Set E)) R = zeros K R := by
  exact Set.Subset.antisymm (fun _ hx => ⟨hx.1.1,hx.2⟩)
    fun _ hx => ⟨⟨hx.1,hu (Submodule.subset_span hx)⟩,hx.2⟩

theorem section_space (hu : Submodule.span ℝ (zeros K R) ≤ P) :
    flatSpace (K ∩ (P : Set E)) R ≤ P ⊓ flatSpace K R := by
  apply Submodule.span_le.mpr
  rintro y ⟨hy,x,hx,t,ht,he⟩
  rw [section_zeros hu] at he
  exact ⟨hy.2,Submodule.subset_span ⟨hy.1,x,hx.1,t,ht,he⟩⟩

variable [FiniteDimensional ℝ E] [Fintype ι]

theorem section_active (hk : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ x ∈ K, 0 ≤ R x) (hs : ¬Stable K R)
    (hu : Submodule.span ℝ (zeros K R) ≤ P)
    (hp : (bounded K R).dualCoannihilator ≤ P) (hh : h ∈ DualFace K R)
    (hres : ∃ x ∈ P, 0 < h x ∧ ∀ i, F i x ≤ 0) :
    ∃ s : Finset ι, s ⊆ live K F R ∧
      s.card + 2 * finrank ℝ (Submodule.span ℝ (zeros K R)) + 3 ≤ 2 * finrank ℝ P ∧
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
    hu' hh' (r := 1) le_rfl (fun _ => hres)
  have hb := Submodule.finrank_mono (section_space hu)
  have hgap := residual_gap hr hs hp
  unfold live at hact
  rw [section_zeros hu] at hact hcard hcov
  exact ⟨s,hact,by omega,fun _ hx hx' => hcov _ ⟨hx,hx'⟩ hx'⟩

end TangentChains.LimitRank
