import CutOverlaps.PlaceSelectFieldMulti
import Mathlib.RingTheory.Localization.Integral

noncomputable section
open Set Filter
open scoped Classical
namespace CutOverlaps.PlaceSelect.FieldTools

open MvPolynomial

variable {n : ℕ}

theorem coefficients (T : Set (MvPolynomial (Fin n) ℚ)) (h : T.Finite) :
    ∃ D : Set ℚ, D.Finite ∧
      ∀ p ∈ T, p ∈ Set.range (MvPolynomial.map (σ:=Fin n) (Subring.closure D).subtype) := by
  let D := ⋃ p ∈ T, (fun i => coeff i p) '' (p.support:Set (Fin n →₀ ℕ))
  have fin : D.Finite := h.biUnion (fun p _ => p.support.finite_toSet.image _)
  let R := Subring.closure D
  refine ⟨D,fin,?_⟩
  intro p hp
  have inside (i) (hi : i ∈ p.support) : coeff i p ∈ R :=
    Subring.subset_closure (s:=D) (Set.mem_iUnion₂.mpr ⟨p,hp,i,hi,rfl⟩)
  let c (i) : R := if hi : i ∈ p.support then ⟨coeff i p,inside i hi⟩ else 0
  refine ⟨∑ i ∈ p.support, monomial i (c i),?_⟩
  rw [map_sum]
  apply Eq.trans _ p.as_sum.symm
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_monomial]
  simp only [c,dif_pos hi]
  rfl

/-- Keep just the finitely many rational coefficients occurring in
the finitely many integral equations furnished by normalization. -/
theorem spread (S : Set ℂ) (h : S.Finite) (u : MvPolynomial (Fin n) ℚ →+* ℂ)
    (integral : ∀ x ∈ S, u.IsIntegralElem x) :
    ∃ D : Set ℚ, D.Finite ∧ ∀ x ∈ S,
      (u.comp (MvPolynomial.map (Subring.closure D).subtype)).IsIntegralElem x := by
  choose! p monic zero using integral
  let T := ⋃ x ∈ S, (p x).coeff '' ((p x).support : Set ℕ)
  obtain ⟨D,fin,ok⟩ := coefficients T (h.biUnion
    (fun x _ => (p x).support.finite_toSet.image _))
  let j := MvPolynomial.map (σ:=Fin n) (Subring.closure D).subtype
  refine ⟨D,fin,?_⟩
  intro x hx
  have cover : p x ∈ Polynomial.lifts j := by
    apply (Polynomial.lifts_iff_coeff_lifts _).mpr
    intro m
    by_cases hm : m ∈ (p x).support
    · exact ok _ (mem_iUnion₂.mpr ⟨x,hx,m,hm,rfl⟩)
    exact ⟨0,(map_zero j).trans (Polynomial.notMem_support_iff.mp hm).symm⟩
  obtain ⟨q,e,_,m⟩ := Polynomial.lifts_and_natDegree_eq_and_monic cover (monic x hx)
  exact ⟨q,m,by rw [←Polynomial.eval₂_map,e]; exact zero x hx⟩

end CutOverlaps.PlaceSelect.FieldTools
