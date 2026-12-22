import EntropySubgroups.Model.Separation
import EntropySubgroups.Core.Character

/-!
# Character extraction for an arbitrary ambient abelian group

Only the input labels need to be finite. The resulting set is cut down
to actual signal values, so extending the character beyond the generated
subgroup does not affect the short-arc condition.
-/

noncomputable section

open Finset Real
open EntropyIncrements.Gauss

namespace EntropySubgroups.Model

/-- The weighted finite-group character theorem without any cardinality
restriction on the ambient group. -/
theorem exists_concentrated_character {Ω G : Type*} [Fintype Ω] [AddCommGroup G]
    [DecidableEq G] (w : Ω → ℝ) (Y : Ω → G)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) {L : ℝ} (hL : 1 ≤ L)
    (hsep : Separated w Y (exp (6400 * (1 + doubling w Y)) * L)) :
    ∃ (χ : G →+ AddCircle (1 : ℝ)) (A : Finset G), L ≤ discreteEntropy w (χ ∘ Y) ∧
      (∀ a ∈ A, ∀ c ∈ A, ‖χ (a - c)‖ ≤ exp (-L)) ∧
      1 / 2 ≤ ∑ i, if Y i ∈ A then w i else 0 := by
  classical
  obtain ⟨B, hB, hf, Z, hZ, _, hd, hsepZ, hext⟩ := exists_finite_model w Y hw hs hsep
  rw [← hd] at hsepZ
  obtain ⟨χ, S, hent, hclose, hmass⟩ :=
    Core.exists_concentrated_character w Z hw hs hL hsepZ
  obtain ⟨ψ, hψ⟩ := hext χ
  let A := (univ.filter (fun i => Z i ∈ S)).image Y
  have hmem (i : Ω) : Y i ∈ A ↔ Z i ∈ S := by
    constructor
    · intro hi
      obtain ⟨j, hj, hji⟩ := mem_image.mp hi
      rw [← (hZ j i).mpr hji]
      exact (mem_filter.mp hj).2
    · intro hi
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩, rfl⟩
  refine ⟨ψ, A, ?_, ?_, ?_⟩
  · have he : ψ ∘ Y = χ ∘ Z := funext hψ
    rwa [he]
  · intro a ha c hc
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hc
    rw [map_sub, hψ, hψ, ← map_sub]
    exact hclose _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2
  · simpa only [hmem] using hmass

end EntropySubgroups.Model
