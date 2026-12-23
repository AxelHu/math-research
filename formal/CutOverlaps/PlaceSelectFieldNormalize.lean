import CutOverlaps.PlaceSelectFieldSpread
import CutOverlaps.HistoryFieldRational

noncomputable section
open Set Filter
open scoped Classical
namespace CutOverlaps.PlaceSelect.FieldTools

open MvPolynomial Places

/-- Normalize over ℚ first. Only finitely many rational coefficients
need to be retained in the integral equations on the original set. -/
theorem normalize (S : Set ℂ) (h : S.Finite) :
    ∃ n : ℕ, ∃ u : MvPolynomial (Fin n) ℚ →+* ℂ,
      Function.Injective u ∧ (∀ x, u (C x) = algebraMap ℚ ℂ x) ∧
        (∀ x ∈ S, u.IsIntegralElem x) := by
  let A := Algebra.adjoin ℚ S
  letI : Algebra.FiniteType ℚ A := Algebra.FiniteType.adjoin_of_finite h
  obtain ⟨n,g,inj,integral⟩ := exists_integral_inj_algHom_of_fg ℚ A
  let j := A.val.toRingHom
  refine ⟨n,j.comp g.toRingHom,Subtype.val_injective.comp inj,?_,?_⟩
  · exact fun x => (A.val.comp g).commutes x
  intro x hx
  let a : A := ⟨x,Algebra.subset_adjoin hx⟩
  exact (integral a).map j

theorem narrow_variables {n : ℕ} {u : MvPolynomial (Fin n) ℚ →+* ℂ}
    (inj : Function.Injective u) (fix : ∀ x, u (C x) = algebraMap ℚ ℂ x)
    {D : Set ℚ} (h : D.Finite) :
    Narrow (Set.range (u.comp (MvPolynomial.map (Subring.closure D).subtype))) := by
  let R := Subring.closure D
  have i : Function.Injective (MvPolynomial.map (σ:=Fin n) R.subtype) :=
    MvPolynomial.map_injective _ Subtype.val_injective
  apply multivariate n (u.comp (MvPolynomial.map R.subtype)) (inj.comp i)
  apply below (rational D h)
  rintro _ ⟨x,rfl⟩
  exact ⟨x.val,x.property,by rw [RingHom.comp_apply,RingHom.comp_apply,map_C,fix];rfl⟩

end CutOverlaps.PlaceSelect.FieldTools
