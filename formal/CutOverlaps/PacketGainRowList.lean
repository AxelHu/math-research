import CutOverlaps.PacketGainRowGrid
import CutOverlaps.ShortLists

/-! The same three-element list works on the whole path space, with
no countability hypothesis on paths. Its conditional price is paid
only in the boundary strip. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Line

variable {K : Set unitInterval} (q : Source K)
open scoped Classical

def three := bits (1 / (3:ℝ))

theorem three_nonneg : 0 ≤ three := bits_nonneg (by norm_num) (by norm_num)

section
variable {Ω : Type*} [MeasurableSpace Ω] {Y R : Cells Ω} {f : Ω → ℝ} {v : ℕ} {θ : ℝ}

theorem triple (known : ∀ x y, y ∈ Y.atPoint x ↔ digit v θ (f y) = digit v θ (f x))
    (near : ∀ x y, y ∈ R.atPoint x → |f x - f y| ≤ period v) : Lists Y R 3 := by
  intro x
  let d := fun z => digit v θ (f z)
  let choices (i : Fin 3) := {z | d z = d x + i.val - 1}
  refine ⟨Finset.univ.image choices,Finset.card_image_le.trans (by simp),?_⟩
  intro y hy
  have small := near x y hy
  have a : d x ≤ d y + 1 := neighbor_le small
  rw [abs_sub_comm] at small
  have b : d y ≤ d x + 1 := neighbor_le small
  let i : Fin 3 := ⟨(d y + 1 - d x).toNat,by omega⟩
  have eq : d x + i.val - 1 = d y := by dsimp only [i]; omega
  refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
  unfold choices
  rw [eq]
  ext z
  exact (known y z).symm

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem fixed_bill (known : ∀ x y, y ∈ Y.atPoint x ↔ digit v θ (f y) = digit v θ (f x))
    (close : ∀ x y, y ∈ R.atPoint x → |f x - f y| ≤ period v) :
    entropy μ univ Y R ≤ three := by
  have h := (triple known close).price μ (by decide) MeasurableSet.univ
  rw [probReal_univ,one_mul] at h
  exact h

theorem fringe_bill (known : ∀ x y, y ∈ Y.atPoint x ↔ digit v θ (f y) = digit v θ (f x))
    (hv : 0 < v) (close : ∀ x y, y ∈ R.atPoint x → |f x - f y| ≤ radius v) :
    entropy μ univ Y R ≤ μ.real (strip f v θ (radius v)) * three := by
  have le : radius v ≤ period v := by
    have one : (1:ℝ) ≤ v := by exact_mod_cast hv
    exact div_le_self (period_pos v).le (by linarith only [one] : (1:ℝ) ≤ 8*v)
  have ls := triple known (R := R) (fun x y h => (close x y h).trans le)
  refine ls.rare μ (by decide) (B := strip f v θ (radius v)) ?_
  intro x outside y hy
  exact (known x y).mpr (no_edge outside (close x y hy)).symm

end

end DistinctPressure.PacketGain
