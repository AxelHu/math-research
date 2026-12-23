import CutOverlaps.PlaceSelectFieldNormalize
import CutOverlaps.PlaceSelectFieldAdjoin

/-! Finitely generated complex subrings have a well-founded,
bound-dependent family of absolute-value tests. -/

noncomputable section
open Set
open scoped Classical
namespace CutOverlaps.Places
open PlaceSelect.FieldTools

theorem closure (S : Set ℂ) (h : S.Finite) :
    Narrow (↑(Subring.closure S) : Set ℂ) := by
  obtain ⟨n,u,inj,fix,integral⟩ := PlaceSelect.FieldTools.normalize S h
  obtain ⟨D,fin,keep⟩ := spread S h u integral
  let R := Subring.closure D
  let v := MvPolynomial.map (σ:=Fin n) R.subtype
  have iv : Function.Injective v := MvPolynomial.map_injective _ Subtype.val_injective
  letI := count_mv R n
  exact integral_adjoin (u.comp v) (inj.comp iv) (narrow_variables inj fix fin) S h keep

end CutOverlaps.Places
