module
public import CommutingLifts.CollisionsLabelImage

/-!
# Polynomial maps from the original constant flags, also when a pair changes orientation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

universe u


namespace Labelled
open Split Regular Motion Bridge

variable {I : Type u} [LinearOrder I] [Fintype I] (A B D : Labelled I)
    {s n t m : ℕ} {K L : Type*} [Field K] [LinearOrder L] [Fintype L]

attribute [local instance high] regionEq


open MvPolynomial Filtered Reindex

variable {A B D} {P : Matrix (Std B.V) (Std A.V) K}
    {Q : Matrix (Std D.V) (Std B.V) K}
    {c : I → Clr s} {π σ : Part s}


omit [Fintype I] [LinearOrder I] in
theorem pass_separated (hp : Carries P (A.origin K) (B.origin K))
    {v} (hv : v ∈ A.ambient K ⊥) :
    pass P (A.relabel B) v ∈ B.ambient K ⊥ := by
  rw [ambient_bot] at hv
  refine by_columns _ _ _ _ ?_ hv
  intro i
  change pass P _ (MvPolynomial.C ∘ (A.scalarBase K).col i) ∈ _
  rw [constants]
  apply B.include_constant
  exact hp (by rw [origin_eq]; exact each_column _ _)

omit [Fintype I] in
theorem pass_pair (d : Edge I)
    (hp : ∀ j, Carries P (A.filtration K d j) (B.filtration K d j))
    {v} (hv : v ∈ A.paired K d) :
    pass P (A.relabel B) v ∈ B.paired K d := by
  rw [paired,ambient,pair_image _ _ (separate_inj A.base) A.onto] at hv
  refine by_columns _ _ _ _ ?_ hv
  intro i
  let e := A.edge d
  let ρ := onePair A.fresh.c e
  let l := A.fresh.w (standard A.V) ρ i
  let w := (Bridge.scalar A.fresh (standard A.V) (point K e) ρ).col i
  change pass P _ (Filtered.lift (delta K (A.edge d)) l w) ∈ _
  rw [lift_map]
  have hh : Filtered.lift (delta K (B.edge d)) l (P *ᵥ w) ∈ B.paired K d :=
    (flag_test B.fresh _ (separate_inj B.base) B.onto _ _ _).mp (hp l (low_col _ _ i))
  obtain ⟨a,ha⟩ := A.root_dvd B K d
  have he : Filtered.lift (rename (A.relabel B) (delta K (A.edge d))) l (P *ᵥ w) =
      a^l • Filtered.lift (delta K (B.edge d)) l (P *ᵥ w) := by
    funext j
    rw [ha,Filtered.lift,Pi.smul_apply,Filtered.lift,smul_eq_mul,mul_pow,mul_comm _ (a^l),
      mul_assoc]
  exact he.symm ▸ (B.paired K d).smul_mem (a^l) hh

/-- The conditions involve only constant actions on flags. -/
structure CarriesAt (A B : Labelled I) (P : Matrix (Std B.V) (Std A.V) K)
    (c : I → Clr s) (π : Part s) : Prop where
  ground : Carries P (A.origin K) (B.origin K)
  cuts : ∀ d : Edge I, joins c π d →
    ∀ j, Carries P (A.filtration K d j) (B.filtration K d j)

namespace CarriesAt

omit [Fintype I] in
theorem transport (hp : CarriesAt A B P c π)
    {v} (hv : v ∈ A.ambient K (spread (A.setting c) π)) :
    pass P (A.relabel B) v ∈ B.ambient K (spread (B.setting c) π) := by
  rw [ambient,intersection _ _ (separate_inj A.base)] at hv
  rw [ambient,intersection _ _ (separate_inj B.base)]
  refine ⟨pass_separated hp.ground hv.1,?_⟩
  intro e he
  obtain ⟨d,rfl⟩ := B.edge_onto e
  have hd := (B.internal c π d).mp he
  exact pass_pair d (hp.cuts d hd) (hv.2 _ ((A.internal c π d).mpr hd))

omit [Fintype I] in
theorem factor (hp : CarriesAt A B P c π) :
    ∃ M, basis (B.setting c) K π * M =
      P.map MvPolynomial.C * (basis (A.setting c) K π).map (rename (A.relabel B)) := by
  apply factor_matrix
  intro i
  exact hp.transport (each_column (basis (A.setting c) K π) i)

end CarriesAt
end Labelled

end Collisions

end
end CommutingLifts
