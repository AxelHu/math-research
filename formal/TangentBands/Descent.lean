import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-! Descent to a moving hyperplane in the output.
The projection dimension functional is used only through the bound
for adjoining one row. -/

namespace TangentBands

open Submodule
open scoped RealInnerProductSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def clean (T : Set (E →ₗ[ℝ] E)) (W : Submodule ℝ E) : Prop :=
  ∀ U : Submodule ℝ E, U ≤ W → (∀ A ∈ T, ∀ v ∈ U, A v ∈ U) → U = ⊥

theorem clean_mono {T : Set (E →ₗ[ℝ] E)} {V W : Submodule ℝ E}
    (hc : clean T W) (h : V ≤ W) : clean T V :=
  fun U hU => hc U (hU.trans h)

theorem moving {T : Set (E →ₗ[ℝ] E)} {W : Submodule ℝ E}
    (hn : W ≠ ⊥) (hc : clean T W) :
    ∃ A ∈ T, ∃ x ∈ W, A x ∉ W := by
  by_contra! h
  exact hn (hc W le_rfl h)

/-- There is no need for the extra test vector in the smaller row space
to be orthogonal to the old, larger one. -/
theorem descend (D : Submodule ℝ E → ℝ) (cap : ∀ U v,
    D (U ⊔ ℝ ∙ v) ≤ D U + 1)
    (V : Submodule ℝ E) (w : E)
    (k δ : ℝ) (hδ : 4*δ < 1)
    (hD : k-δ < D (V ⊔ ℝ ∙ w))
    (hX : ∀ x, x ∉ V ⊔ ℝ ∙ w → k+3*δ < D ((V ⊔ ℝ ∙ w) ⊔ ℝ ∙ x)) :
    (k-1)-δ < D V ∧ ∀ x, x ∉ V → (k-1)+3*δ < D (V ⊔ ℝ ∙ x) := by
  constructor
  · linarith only [cap V w,hD]
  intro x hx
  by_cases hm : x ∈ V ⊔ ℝ ∙ w
  · have he : V ⊔ ℝ ∙ x = V ⊔ ℝ ∙ w := by
      apply le_antisymm (sup_le le_sup_left (by rw [span_singleton_le_iff_mem]; exact hm))
      apply sup_le le_sup_left
      rw [span_singleton_le_iff_mem]
      obtain ⟨v,hv,z,hz,he⟩ := mem_sup.mp hm
      obtain ⟨r,rfl⟩ := mem_span_singleton.mp hz
      have hr : r ≠ 0 := by
        intro hr
        rw [hr, zero_smul, add_zero] at he
        exact hx (he ▸ hv)
      have hi : r • w ∈ V ⊔ ℝ ∙ x := by
        have hv' : v ∈ V ⊔ ℝ ∙ x := (show V ≤ V ⊔ ℝ ∙ x from le_sup_left) hv
        have hx' : x ∈ V ⊔ ℝ ∙ x :=
          (show ℝ ∙ x ≤ V ⊔ ℝ ∙ x from le_sup_right) (mem_span_singleton_self x)
        have hxx : v + r • w ∈ V ⊔ ℝ ∙ x := he.symm ▸ hx'
        simpa only [add_sub_cancel_left] using (V ⊔ ℝ ∙ x).sub_mem hxx hv'
      simpa [hr] using (V ⊔ ℝ ∙ x).smul_mem r⁻¹ hi
    rw [he]
    linarith only [hδ,hD]
  · have h := hX x hm
    rw [sup_right_comm] at h
    linarith only [h,cap (V ⊔ ℝ ∙ x) w]

end TangentBands
