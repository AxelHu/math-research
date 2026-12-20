import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Injectivity on coordinate slices of a surjective real linear map

The selected coordinates index a basis of the target among the images of the
standard coordinate vectors. They depend on the map only, not on any coding.
-/

namespace ExactProfiles.Vectors

open scoped BigOperators
open Submodule

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- On every translate of the selected coordinate subspace, the quotient is injective.
No dimension or nonemptiness assumptions are needed in addition to surjectivity. -/
theorem exists_coordinate_slice (F : (Fin d → ℝ) →ₗ[ℝ] E) (hF : Function.Surjective F) :
    ∃ I : Finset (Fin d), I.card = Module.finrank ℝ E ∧
      ∀ x y : Fin d → ℝ, (∀ i ∉ I, x i = y i) → F x = F y → x = y := by
  classical
  let v : Fin d → E := fun i ↦ F (Pi.single i 1)
  have expand (x : Fin d → ℝ) : F x = ∑ i, x i • v i := by
    simpa only [map_sum, map_smul, v] using congrArg F (pi_eq_sum_univ' x)
  obtain ⟨s, _, _, hspan, hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℝ v) (Set.empty_subset (Set.univ : Set (Fin d)))
  let I := s.toFinset
  have hI : (I : Set (Fin d)) = s := Set.coe_toFinset s
  have hliI : LinearIndepOn ℝ v (I : Set (Fin d)) := hI.symm ▸ hli
  have hfull : ⊤ ≤ span ℝ (Set.range (fun i : I ↦ v i)) := by
    have himg : Set.range (fun i : I ↦ v i) = v '' s := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i, hI ▸ i.property, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, (Set.mem_toFinset).mpr hi⟩, rfl⟩
    rw [himg]
    intro z _
    obtain ⟨x, rfl⟩ := hF z
    rw [expand]
    exact sum_mem fun i _ ↦ smul_mem _ _ (hspan ⟨i, Set.mem_univ i, rfl⟩)
  let b : Module.Basis I ℝ E := Module.Basis.mk hliI hfull
  refine ⟨I, (Module.finrank_eq_card_finset_basis b).symm, ?_⟩
  intro x y hout hxy
  let c : Fin d → ℝ := x - y
  have hc (i : Fin d) (hi : i ∉ I) : c i = 0 := sub_eq_zero.mpr (hout i hi)
  have hsum : ∑ i ∈ I, c i • v i = 0 := calc
    ∑ i ∈ I, c i • v i = ∑ i, c i • v i :=
      Finset.sum_subset (Finset.subset_univ I) (fun i _ hi ↦ by rw [hc i hi, zero_smul])
    _ = F c := (expand c).symm
    _ = 0 := by simp only [c, map_sub, hxy, sub_self]
  have hon := (linearIndepOn_iff'.mp hliI) I c (by rfl) hsum
  funext i
  by_cases hi : i ∈ I
  · exact sub_eq_zero.mp (hon i hi)
  · exact hout i hi

/-- Replace just the coordinates selected by `I` using the indicated encoders. -/
def place {L : Type*} (I : Finset (Fin d)) (e : Fin d → L → ℝ)
    (fixed : Fin d → ℝ) (w : I → L) (i : Fin d) : ℝ :=
  if hi : i ∈ I then e i (w ⟨i, hi⟩) else fixed i

universe u

/-- A single set of coordinates works simultaneously for every alphabet, every
family of coordinatewise injections, and every assignment off the chosen set. -/
theorem exists_alphabet_slice (F : (Fin d → ℝ) →ₗ[ℝ] E) (hF : Function.Surjective F) :
    ∃ I : Finset (Fin d), I.card = Module.finrank ℝ E ∧
      ∀ (L : Type u) (e : Fin d → L → ℝ), (∀ i, Function.Injective (e i)) →
        ∀ fixed : Fin d → ℝ, Function.Injective (fun w : I → L ↦ F (place I e fixed w)) := by
  obtain ⟨I, hcard, hs⟩ := exists_coordinate_slice F hF
  refine ⟨I, hcard, ?_⟩
  intro L e he fixed w w' hw
  have hx := hs (place I e fixed w) (place I e fixed w')
    (fun i hi ↦ by simp only [place, dif_neg hi]) hw
  funext i
  apply he i
  simpa only [place, dif_pos i.property] using congrFun hx i

end ExactProfiles.Vectors
