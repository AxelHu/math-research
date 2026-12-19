import OrbitImages.Range.Projection
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! The three column ranks are constant along the whole rotation
orbit of a tested kernel. Actual derivatives can be used as the observation. -/

noncomputable section
open Set Module OrbitLinear OrbitFlags

namespace OrbitRange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ι : Type*}

theorem rotated_dim (u : ι → Orth E) (g : rotations u) {A : Submodule ℝ E}
    (ha : (symmetries u).Fixed A) (W : Submodule ℝ E) :
    (subrank E).dim (rotate g.val W ⊓ A) = (subrank E).dim (W ⊓ A) := by
  have h := symmetries_meet u g W A
  rw [ha g] at h
  change (subrank E).dim ((symmetries u).act g W ⊓ A) = _
  rw [← h, Rank.dim, (symmetries u).preserve]
  rfl

theorem rotated_columns (u : ι → Orth E) (g : rotations u) {A : Submodule ℝ E}
    (ha : (symmetries u).Fixed A) (W : Submodule ℝ E) :
    finrank ℝ (A.map (projection (rotate g.val W))) = finrank ℝ (A.map (projection W)) := by
  apply (Nat.cast_injective (R := ℝ))
  rw [column_rank,column_rank,rotated_dim u g ha]

theorem rotated_quotient (u : ι → Orth E) (g : rotations u)
    {p : Trial (Submodule ℝ E)} {s : ℝ}
    (hp : Across (symmetries u) s p.a p.b) (z : ℝ) (W : Submodule ℝ E) :
    Model.quotient (subrank E) s p z (rotate g.val W) =
    Model.quotient (subrank E) s p z W := by
  have hw : (subrank E).dim (rotate g.val W) = (subrank E).dim W := by
    rw [← inf_top_eq (rotate g.val W),rotated_dim u g (symmetries u).top,inf_top_eq]
  rw [Model.quotient, Model.quotient, pair, pair, rotated_dim u g hp.left,
    rotated_dim u g hp.right,hw]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def analytic (u : ι → Orth E) (F₀ : E → F) (Ω : Set E) (hne : Ω.Nonempty) :
    Model (symmetries u) :=
  letI : Nonempty Ω := hne.to_subtype
  observed u (fun x : Ω => (fderiv ℝ F₀ x).toLinearMap)

set_option maxHeartbeats 800000 in
theorem analytic_rank (u : ι → Orth E) (F₀ : E → F) (Ω : Set E) (hne : Ω.Nonempty)
    (V : Submodule ℝ E) :
    ∃ x ∈ Ω, finrank ℝ (V.map (fderiv ℝ F₀ x).toLinearMap) = (analytic u F₀ Ω hne).rank V ∧
      ∀ y ∈ Ω, finrank ℝ (V.map (fderiv ℝ F₀ y).toLinearMap) ≤
        finrank ℝ (V.map (fderiv ℝ F₀ x).toLinearMap) := by
  letI : Nonempty Ω := hne.to_subtype
  let T (x : Ω) := (fderiv ℝ F₀ x).toLinearMap
  obtain ⟨x,hx⟩ := rank_attained T V
  refine ⟨x,x.property,hx,?_⟩
  intro y hy
  change finrank ℝ (V.map (T ⟨y,hy⟩)) ≤ finrank ℝ (V.map (T x))
  rw [hx]
  exact le_csSup (ranks_bounded T V) (show _ ∈ range (fun i : Ω => finrank ℝ (V.map (T i))) from
    ⟨⟨y,hy⟩,rfl⟩)

theorem analytic_kernels (u : ι → Orth E) (F₀ : E → F) (Ω : Set E) (hne : Ω.Nonempty)
    (V : Submodule ℝ E) :
    (analytic u F₀ Ω hne).kernels V ↔
    (range fun g : rotations u => V.map g.val.val.toLinearMap).Finite :=
  (rotations_iff u V).symm

end OrbitRange
