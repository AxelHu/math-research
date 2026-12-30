module

public import PriceRecordSingle.Duplicate

/-! One station for each finite-field readout. Each station may mix the
entire tuple. Relate arbitrary word counts to the two-copy readout
criterion, and specialize to one, two and at least three records. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordSingle

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle PhasePrices.RecordArity

universe u

variable {K : Type u} [Field K] {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]
  {X Y : Type u} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  {L : J → I → K} {f : Phase I X} {g : Phase I Y}

omit [Fintype J] [Fintype R] in
theorem observations_erasure (n : Normalized L) :
    Erasure (observations (R := R) (X := X) L) := by
  intro j x y h
  exact funext fun i => normalized_erasure n j (x i) (y i)
    (fun t ht => congrFun (h t ht) i)

variable [Fintype X] [Fintype Y] [DecidableEq I] [DecidableEq J]

def LU (R : Type*) [Fintype R] [DecidableEq R] (L : J → I → K)
    (f : Phase I X) (g : Phase I Y) : Prop :=
  Comparison (observations L) (observations L) (value R f) (value R g)

theorem lu_iff_double [DecidableEq R] (n : Normalized L) :
    LU R L f g ↔ RecordArity.LU R L f g :=
  comparison_iff_double (observations_erasure n)

theorem lu_iff_raw [DecidableEq R] (n : Normalized L) :
    LU R L f g ↔ Raw R L f g :=
  (lu_iff_double n).trans (RecordArity.lu_iff_raw n)

theorem lu_iff_corrects [Nonempty R] [DecidableEq R] (n : Normalized L) :
    LU R L f g ↔ ∃ (P : R → (X ≃ₗ[K] Y)) (b : I → Y), Corrects L f g P b :=
  (lu_iff_raw n).trans (raw_iff n)

theorem one (n : Normalized L) :
    LU (Fin 1) L f g ↔ Nonempty (X ≃ₗ[K] Y) :=
  (lu_iff_double n).trans (RecordArity.one n)

theorem one_same (L : J → I → K) (n : Normalized L) (f g : Phase I X) :
    LU (Fin 1) L f g :=
  (one n).mpr ⟨LinearEquiv.refl K X⟩

theorem two (n : Normalized L) :
    LU (Fin 2) L f g ↔ RecordUnitary.LU L f g :=
  (lu_iff_double n).trans (RecordArity.two n)

variable [Nonempty J]

theorem two_bilateral (n : Normalized L) :
    LU (Fin 2) L f g ↔ ∃ (Q : X ≃ₗ[K] Y) (b : I → Y) (A : Module.End K X),
      Bilateral L f (affine g Q.toLinearMap b) A :=
  (lu_iff_double n).trans (RecordArity.two_bilateral n)

theorem many [Finite K] (n : Normalized L) {d : ℕ} (hd : 3 ≤ d) :
    LU (Fin d) L f g ↔ AffineEq L f g :=
  (lu_iff_double n).trans (RecordArity.many n hd)

theorem many_original [Finite K] (n : Normalized L) {d : ℕ} (hd : 3 ≤ d) :
    LU (Fin d) L f g ↔ OriginalLU L f g :=
  (lu_iff_double n).trans (RecordArity.many_original n hd)

theorem original_to_record [Nonempty R] [DecidableEq R] (n : Normalized L)
    (h : OriginalLU L f g) : LU R L f g :=
  (lu_iff_double n).mpr (RecordArity.original_to_record n h)

end PhasePrices.RecordSingle
