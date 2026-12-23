import CutOverlaps.PlaceSelectArch

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

variable {D E : Finset Mat} {v : Place} {X L R : Mat}

theorem Stable.inverse (k : Kind v) (ok : ∀ Y ∈ D, Signed Y)
    (h : X ∈ words D) (good : Limited v D) : Stable v D X⁻¹ := by
  rcases k with na | ⟨ι,e⟩
  · exact stable_na good h (Signed.word ok h) na
  exact stable_arch ι e ok h good

theorem Retains.sandwich (l : L.det ≠ 0) (r : R.det ≠ 0)
    (ok : ∀ Y ∈ E, Signed Y) (zero : L*R ∈ words E)
    (box : ∀ Y ∈ D, L*Y*R ∈ words E) : Retains D E := by
  intro v k good
  have h (W : Mat) (hw : W ∈ words D) : Stable v E (L*W*L⁻¹) := by
    induction hw using Submonoid.closure_induction with
    | mem Z hz =>
      have b := (Stable.word (v:=v) (box Z hz)).mul (Stable.inverse k ok zero good)
      simpa only [Matrix.mul_inv_rev,mul_assoc,coadj_assoc r] using b
    | one =>
      rw [mul_one,coadj l]
      exact Stable.word (one_mem _)
    | mul X Y _ _ x y =>
      simpa only [mul_assoc,adj_assoc l] using x.mul y
  obtain ⟨C,c⟩ := good
  refine ⟨2*(2*mag v L⁻¹*C)*mag v L, fun W hw => ?_⟩
  have b := h W hw L⁻¹ L (2*(2*mag v L⁻¹*C)*mag v L)
    (fun Z hz => mag_prod (mag_prod (le_refl _) (c Z hz)) (le_refl _))
  simpa only [mul_assoc,adj_assoc l,adj l,mul_one] using b

end CutOverlaps.PlaceSelect
