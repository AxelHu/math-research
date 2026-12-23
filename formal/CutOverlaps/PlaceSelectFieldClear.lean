import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Integer

noncomputable section
open Set Filter
open scoped Classical
namespace CutOverlaps.PlaceSelect.FieldTools

open IsLocalization

theorem count_fraction (R K : Type) [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Countable R] : Countable K := by
  let f (p : R × R) := algebraMap R K p.1 / algebraMap R K p.2
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨x,y,_,e⟩ := IsFractionRing.div_surjective R z
    exact ⟨(x,y),e⟩
  exact onto.countable

theorem clear {R B K : Type} [CommRing R] [IsDomain R] [AddCommGroup B] [Field K]
    [Module R B] [Module.Finite R B] [Algebra R K] [IsFractionRing R K]
    (f : B →ₗ[R] K) :
    ∃ d : K, d ≠ 0 ∧ ∀ x, ∃ r : R, algebraMap R K r = d * f x := by
  obtain ⟨U,top⟩ : (⊤ : Submodule R B).FG := Module.finite_def.mp inferInstance
  obtain ⟨b,h⟩ := exist_integer_multiples (nonZeroDivisors R) U f
  refine ⟨algebraMap R K b.val,(map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (nonZeroDivisors.ne_zero b.property),?_⟩
  intro x
  have mem : x ∈ Submodule.span R (↑U:Set B) := by rw [top]; exact Submodule.mem_top
  change IsInteger R (algebraMap R K b.val * f x)
  rw [←Algebra.smul_def]
  induction mem using Submodule.span_induction with
  | mem i hi => exact h i hi
  | zero => rw [map_zero,smul_zero]; exact isInteger_zero
  | add x y _ _ hx hy => rw [map_add,smul_add]; exact isInteger_add hx hy
  | smul a x _ ih => rw [map_smul,smul_comm b.val]; exact isInteger_smul ih

end CutOverlaps.PlaceSelect.FieldTools
