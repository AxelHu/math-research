module

public import PriceRecordUnitary.Record
public import PriceRecordUnitary.Ket
public import PriceRectangle.States
public import PriceParity.Recover

/-! Full ket-action and state-quotient interfaces. The matching theorem
for repeated affine equivalences removes the extra matching hypothesis
when passing from a positive power to one rectangular record. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordUnitary

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle Finset

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]
  {X Y : Type u} [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] {L : J → I → K}

variable [Fintype X] [Fintype Y] [DecidableEq I]
    {f : Phase I X} {g : Phase I Y}

theorem lu_iff_action [DecidableEq J] :
    LU L f g ↔ ∃ (U V : Gate (I → X) (I → Y)) (M N : J → Gate (X × X) (Y × Y)),
      Action (letters L) (letters L) (phase f) (phase g) U V M N := by
  simp only [action_iff,LU]

/-- Recovery for the given matrices, not just existence of a new
monomial comparison. The letter permutations are shared by both
members of each pair. -/
theorem recover_action [DecidableEq J] (n : Normalized L)
    {U V : Gate (I → X) (I → Y)} {M N : J → Gate (X × X) (Y × Y)}
    (h : Action (letters L) (letters L) (phase f) (phase g) U V M N) :
    ∃ (u v : (I → X) ≃ (I → Y)) (e : J → (X × X) ≃ (Y × Y)),
      Follows U u ∧ Follows V v ∧ Paired M N e ∧
      Witness (letters L) (letters L) (phase f) (phase g) u v e :=
  (normal_iff.mp (action_iff.mp h)).recover
    (letters_separate (fun _ _ e => n.separates (congrFun e)))
    (letters_separate (fun _ _ e => n.separates (congrFun e)))
    (letters_onto (normalized_onto n))

variable [Nonempty J]

theorem action_iff_bilateral [DecidableEq J] (n : Normalized L) :
    (∃ (U V : Gate (I → X) (I → Y)) (M N : J → Gate (X × X) (Y × Y)),
      Action (letters L) (letters L) (phase f) (phase g) U V M N) ↔
    ∃ (Q : X ≃ₗ[K] Y) (b : I → Y) (A : Module.End K X),
      Bilateral L f (affine g Q.toLinearMap b) A :=
  lu_iff_action.symm.trans (lu_iff_bilateral n)

section Codes

variable {K : Type u} [Field K] {L : J → I → K} {a b : Code K I} {m : ℕ}
    [Fintype a.space] [Fintype b.space]

theorem lu_iff_label (n : Normalized L) :
    LU L a.phase b.phase ↔ label L (code L a) = label L (code L b) :=
  (lu_iff_record n).trans (label_eq _ _ _).symm

/-- Any positive power equivalence of phase states gives record LU.
This implication requires no normalization condition on the list. -/
theorem lu_of_power (hm : 0 < m) (h : m • code L a = m • code L b) :
    LU L a.phase b.phase :=
  realize_raw (record_of_power (matching_law L) hm h).raw

end Codes

end PhasePrices.RecordUnitary
