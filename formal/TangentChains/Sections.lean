import TangentChains.SharpDimension

/-! The normalized section and its set of supporting forms. Use the
operator norm on the whole continuous dual, including when the cone
does not span the ambient space. -/

noncomputable section
namespace TangentChains.Sections

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {h g : E →ₗ[ℝ] ℝ} {L : ι → E →ₗ[ℝ] ℝ} {q : E →L[ℝ] ℝ}

def contacts (K : Set E) (h : E →ₗ[ℝ] ℝ) (L : ι → E →ₗ[ℝ] ℝ) :
    Set (E →L[ℝ] ℝ) :=
  {q | q.toLinearMap ∈ DualFace K h ∧ ∃ p ∈ K, h p = 1 ∧ q p = 0 ∧ ∀ i, L i p ≤ 0}

def LowerBound (K : Set E) (h : E →ₗ[ℝ] ℝ) (L : ι → E →ₗ[ℝ] ℝ)
    (g : E →ₗ[ℝ] ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ K, h p = 1 → ε ≤ g p ∨ ∃ i, ε ≤ g p + L i p

def ClosedSections (K : Set E) (m : ℕ) : Prop :=
  ∀ h ∈ DualPos K, ∀ (ι : Type) [Fintype ι], Fintype.card ι < m →
    ∀ L : ι → E →ₗ[ℝ] ℝ, IsClosed (contacts K h L)

def BoundedSections [FiniteDimensional ℝ E] (K : Set E) (m : ℕ) : Prop :=
  ∀ h ∈ DualPos K, ∀ (ι : Type) [Fintype ι], Fintype.card ι < m →
    ∀ (L : ι → E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ), g ∈ DualFace K h →
      LinearMap.toContinuousLinearMap g ∉ contacts K h L → LowerBound K h L g

theorem mem_contacts (hc : ConeHyp K) (hq : q.toLinearMap ∈ DualFace K h)
    {p : E} (hp : p ∈ K) (hh : 0 < h p) (he : q p = 0)
    (hl : ∀ i, L i p ≤ 0) : q ∈ contacts K h L := by
  have hi := (inv_pos.mpr hh).le
  refine ⟨hq,(h p)⁻¹ • p,hc.scale hi hp,?_,?_,?_⟩
  · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hh.ne']
  · rw [map_smul,he,smul_zero]
  intro i
  rw [map_smul,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hi (hl i)

theorem closure_face (hq : q ∈ closure (contacts K h L)) : q.toLinearMap ∈ DualFace K h := by
  intro p hp
  have he : Continuous (fun f : E →L[ℝ] ℝ => f p) :=
    continuous_id.clm_apply continuous_const
  have hn : contacts K h L ⊆ {f : E →L[ℝ] ℝ | 0 ≤ f p} := fun _ hf => (hf.1 _ hp).1
  refine ⟨closure_minimal hn (isClosed_le continuous_const he) hq,?_⟩
  intro hz
  have hv : contacts K h L ⊆ {f : E →L[ℝ] ℝ | f p = 0} := fun _ hf => (hf.1 _ hp).2 hz
  exact closure_minimal hv (isClosed_eq he continuous_const) hq

theorem face_of_control [FiniteDimensional ℝ E] {R : E → ℝ}
    (hh : h ∈ DualFace K R) (hb : Controls K R h) : DualFace K h = DualFace K R := by
  refine Set.Subset.antisymm ?_ (hb.zero fun _ _ he => he)
  intro f hf p hp
  exact ⟨(hf p hp).1,fun hz => (hf p hp).2 ((hh p hp).2 hz)⟩

end TangentChains.Sections
