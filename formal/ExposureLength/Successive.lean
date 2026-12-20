import ExposureLength.Difference

/-! Iterated simultaneous cuts. The forms selected by the recursion
cut the final face out of the starting cone, one at each stage. -/

noncomputable section
namespace TangentChains.Difference

open Reduction Sections Length ChainOptima.Positive
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C X : Set E} {h g q : E →ₗ[ℝ] ℝ} {r m : ℕ}
    {F : ι → E →ₗ[ℝ] ℝ} {R : E → ℝ}

def descend (X : Set E) : ℕ → Set E → Set E
  | 0, C => C
  | r+1, C => descend X r (step X C)

def layers (X : Set E) : ℕ → Set E → Set E
  | 0, C => C
  | r+1, C => layers X r (C ∩ closure (minusCone X C))

theorem descend_subset (X C : Set E) (r : ℕ) : descend X r C ⊆ C := by
  induction r generalizing C with
  | zero => exact Set.Subset.refl _
  | succ r ih => exact Set.Subset.trans (ih _) (step_subset X C)

theorem persist {z : E} (hx : z ∈ X) (hc : z ∈ C) (r : ℕ) : z ∈ descend X r C := by
  induction r generalizing C with
  | zero => exact hc
  | succ r ih => exact ih (survives hx hc)

theorem step_region (X : Set E) (hc : Region C) : Region (step X C) := by
  refine ⟨⟨hc.zero,fun f _ => map_zero f⟩,?_,?_⟩
  · rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨hc.add hx hy,fun f hf => by rw [map_add,hx' f hf,hy' f hf,add_zero]⟩
  rintro t x ht ⟨hx,hx'⟩
  exact ⟨hc.scale ht hx,fun f hf => by rw [map_smul,hx' f hf,smul_zero]⟩

variable [FiniteDimensional ℝ E]

theorem descend_eq (hx : Region X) (hc : Region C) (r : ℕ) :
    descend X r C = layers X r C := by
  induction r generalizing C with
  | zero => rfl
  | succ r ih =>
    rw [descend,layers,← step_eq hx hc]
    exact ih (step_region X hc)

theorem step_hyp (X : Set E) (hc : ConeHyp C) : ConeHyp (step X C) := by
  obtain ⟨u,_,he⟩ := exposing_step X C
  rw [he]
  exact Depth.on_kernel hc u

theorem encode (X C : Set E) (r : ℕ) :
    ∃ L : Fin r → E →ₗ[ℝ] ℝ, (∀ z ∈ X, ∀ i, L i z ≤ 0) ∧
      (∀ z ∈ descend X r C, ∀ i, L i z = 0) ∧
      ∀ z ∈ C, (∀ i, L i z ≤ 0) → z ∈ descend X r C := by
  induction r generalizing C with
  | zero =>
    exact ⟨Fin.elim0,fun _ _ i => Fin.elim0 i,fun _ _ i => Fin.elim0 i,fun _ hz _ => hz⟩
  | succ r ih =>
    obtain ⟨u,hu,he⟩ := exposing_step X C
    obtain ⟨L,hl,hl',hf⟩ := ih (step X C)
    refine ⟨Fin.cons u L,?_,?_,?_⟩
    · intro z hz i
      cases i using Fin.cases with
      | zero => exact hu.2 z hz
      | succ j => exact hl z hz j
    · intro z hz i
      rw [descend] at hz
      cases i using Fin.cases with
      | zero =>
        have hs := descend_subset X _ _ hz
        rw [he] at hs
        exact hs.2
      | succ j => exact hl' z hz j
    intro z hz hneg
    have hs : z ∈ step X C := by
      rw [he]
      exact ⟨hz,le_antisymm (hneg 0) (hu.1 _ hz)⟩
    exact hf z hs fun i => hneg i.succ

end TangentChains.Difference
