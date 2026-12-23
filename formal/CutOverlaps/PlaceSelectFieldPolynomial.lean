import CutOverlaps.PlaceSelectFieldExtract
import CutOverlaps.PlaceSelectFieldSubdegree

noncomputable section
open Set Filter
open scoped Classical
namespace CutOverlaps.PlaceSelect.FieldTools

open Polynomial Places

variable {R : Type} [CommRing R] [IsDomain R] [Countable R]

theorem polynomial (u : R[X] →+* ℂ) (hu : Function.Injective u)
    (base : Narrow (Set.range (u.comp C))) : Narrow (Set.range u) := by
  obtain ⟨v,ultra,ev⟩ := infinity_ring u hu
  refine .cut v (.inl ultra) ?_
  intro r
  obtain ⟨d,large⟩ := exists_nat_gt r
  let n := d+1
  have small (p : R[X]) (bound : v (u p) ≤ r) : p.natDegree < n := by
    by_cases z : p = 0
    · simp [z,n]
    rw [ev p z] at bound
    have le : (p.natDegree:ℝ) < 2^p.natDegree := by exact_mod_cast Nat.lt_two_pow_self
    exact lt_trans (Nat.cast_lt (α:=ℝ) |>.mp ((le.trans_le bound).trans large))
      (Nat.lt_succ_self _)
  choose f ok read using fun i : Fin n => extract u hu n i.val
  refine recover ok (fun i => below base ?_) ?_
  · rintro _ ⟨_,⟨⟨p,rfl⟩,bound⟩,rfl⟩
    exact ⟨p.coeff i.val,(read i p (small _ bound)).symm⟩
  rintro _ ⟨⟨p,rfl⟩,hp⟩ _ ⟨⟨q,rfl⟩,hq⟩ agree
  apply congrArg u
  ext i
  by_cases h : i < n
  · have k := agree ⟨i,h⟩
    rw [read _ _ (small _ hp),read _ _ (small _ hq)] at k
    exact C_injective (hu k)
  rw [coeff_eq_zero_of_natDegree_lt ((small _ hp).trans_le (not_lt.mp h)),
    coeff_eq_zero_of_natDegree_lt ((small _ hq).trans_le (not_lt.mp h))]

end CutOverlaps.PlaceSelect.FieldTools
