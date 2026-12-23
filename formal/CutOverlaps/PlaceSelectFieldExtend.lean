import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import CutOverlaps.PlaceNarrow

noncomputable section
open Set Filter
open scoped Classical
namespace CutOverlaps.PlaceSelect.FieldTools

open Cardinal

/-- Extend a change of coordinates on any countable integral
subring. Only the target needs the full cardinality of ℂ. -/
theorem extend {R L : Type} [CommRing R] [IsDomain R] [Countable R]
    [Field L] [IsAlgClosed L] (large : 𝔠 ≤ #L)
    (u : R →+* ℂ) (v : R →+* L) (hu : Function.Injective u) (hv : Function.Injective v) :
    ∃ σ : ℂ →+* L, ∀ x, σ (u x) = v x := by
  letI := u.toAlgebra
  letI := v.toAlgebra
  letI : FaithfulSMul R ℂ := (faithfulSMul_iff_algebraMap_injective R ℂ).mpr hu
  letI : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr hv
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis R ℂ
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis R L
  have cardL := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ ht mk_le_aleph0 (aleph0_lt_continuum.trans_le large)
  have le : #s ≤ #t := (mk_le_of_injective Subtype.val_injective).trans
    ((mk_complex.le.trans large).trans_eq cardL)
  obtain ⟨e⟩ := (le_def _ _).mp le
  let X := Algebra.adjoin R (Set.range (Subtype.val : s → ℂ))
  let f := (ht.1.comp e e.injective).aevalEquiv
  let Y := Algebra.adjoin R (Set.range ((Subtype.val : t → L) ∘ e))
  let g : X →ₐ[R] L := Y.val.comp (f.toAlgHom.comp hs.1.aevalEquiv.symm.toAlgHom)
  have inj : Function.Injective g :=
    Subtype.val_injective.comp (f.injective.comp hs.1.aevalEquiv.symm.injective)
  letI := g.toRingHom.toAlgebra
  letI : Algebra.IsAlgebraic X ℂ := hs.isAlgebraic
  letI : Module.IsTorsionFree X L := (Module.isTorsionFree_iff_algebraMap_injective (R:=X) (A:=L)).mpr inj
  let h : ℂ →ₐ[X] L := IsAlgClosed.lift
  refine ⟨h.toRingHom,?_⟩
  intro x
  exact (h.commutes (algebraMap R X x)).trans (g.commutes x)

end CutOverlaps.PlaceSelect.FieldTools
