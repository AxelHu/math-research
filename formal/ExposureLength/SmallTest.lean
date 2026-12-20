import ExposureLength.OriginalFace

/-! The subcone can be cut out by at most r homogeneous
halfspaces, where r is the number of steps after the first support. -/

noncomputable section
namespace TangentChains.Difference

open Reduction Sections Length ChainOptima.Positive
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C X : Set E} {h g q : E →ₗ[ℝ] ℝ} {r m : ℕ}
    {F : ι → E →ₗ[ℝ] ℝ} {R : E → ℝ}

def CutWithin (K X : Set E) (r : ℕ) : Prop :=
  ∃ n ≤ r, ∃ L : Fin n → E →ₗ[ℝ] ℝ, X = subcone K L

theorem small_subcone [Fintype ι] (K : Set E) (L : ι → E →ₗ[ℝ] ℝ)
    (hb : Fintype.card ι ≤ r) : CutWithin K (subcone K L) r := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,hb,L ∘ e,?_⟩
  ext z
  refine ⟨fun hz => ⟨hz.1,fun i => hz.2 (e i)⟩,?_⟩
  rintro ⟨hz,hz'⟩
  refine ⟨hz,fun i => ?_⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  exact hz' j

def SmallRatio (K : Set E) (r : ℕ) : Prop :=
  ∃ g ∈ DualPos K, ∃ X ⊆ K, Region X ∧ IsClosed X ∧ CutWithin K X r ∧
    ∃ h ∈ normals K (terminal K X g r), ratio X g h

def SmallContact [FiniteDimensional ℝ E] (K : Set E) (r : ℕ) : Prop :=
  ∃ g ∈ DualPos K, ∃ X ⊆ K, Region X ∧ IsClosed X ∧ CutWithin K X r ∧
    nearby X g (normals K (terminal K X g r))

theorem SmallRatio.test (h : SmallRatio K r) : RatioTest K r := by
  obtain ⟨g,hg,X,hx,hr,hc,_,he⟩ := h
  exact ⟨g,hg,X,hx,hr,hc,he⟩

theorem SmallContact.test [FiniteDimensional ℝ E] (h : SmallContact K r) : ContactTest K r := by
  obtain ⟨g,hg,X,hx,hr,hc,_,he⟩ := h
  exact ⟨g,hg,X,hx,hr,hc,he⟩

end TangentChains.Difference
