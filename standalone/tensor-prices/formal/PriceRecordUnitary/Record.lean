module

public import PriceRecordUnitary.Normalized
public import PriceRectangle.Repeated

/-! Local unitary equivalence for the two-word record. It is expressed
by normalized complex coefficient arrays with independent gates at
the two whole words and at both copies of each paired readout. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordUnitary

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle Finset

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]
  {X Y : Type u} [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] {L : J → I → K}

def letters (L : J → I → K) (x y : I → X) (j : J) : X × X :=
  (Parity.read L j x,Parity.read L j y)

def phase (f : Phase I X) (x y : I → X) : UnitAddCircle := f (x+y)

omit [Fintype J] in
theorem letters_separate (h : Function.Injective (fun x : I → X => fun j => Parity.read L j x)) :
    Separates (letters (X := X) L) := by
  intro x y z w e
  exact ⟨h (funext fun j => congrArg Prod.fst (congrFun e j)),
    h (funext fun j => congrArg Prod.snd (congrFun e j))⟩

omit [Fintype J] in
theorem letters_onto (h : ∀ j, Function.Surjective (Parity.read (X := X) L j)) :
    ∀ j c, ∃ x y, letters (X := X) L x y j = c := by
  intro j c
  obtain ⟨x,hx⟩ := h j c.1
  obtain ⟨y,hy⟩ := h j c.2
  exact ⟨x,y,Prod.ext hx hy⟩

omit [Fintype J] in
theorem normalized_onto (n : Normalized L) (j : J) :
    Function.Surjective (Parity.read (X := X) L j) := by
  obtain ⟨i,hi⟩ := n.touch j
  intro a
  exact ⟨Pi.single i a,by rw [read_axis,hi,one_smul]⟩

variable {f : Phase I X} {g : Phase I Y}

/-- Exact match between the array witnesses and the recorded
permutation criterion. No assumption on the readout list is needed. -/
theorem witness_iff_raw :
    (∃ (u v : (I → X) ≃ (I → Y)) (e : J → (X × X) ≃ (Y × Y)),
      Witness (letters L) (letters L) (phase f) (phase g) u v e) ↔ RawRecord L f g := by
  constructor
  · rintro ⟨u,v,e,he,a,c,t,ht⟩
    exact ⟨u,v,e,fun j x y => (congrFun (he x y) j).symm,
      a,c,fun j r s => t j (r,s),ht⟩
  · rintro ⟨u,v,e,he,a,c,t,ht⟩
    exact ⟨u,v,e,fun x y => funext fun j => (he j x y).symm,
      a,c,fun j s => t j s.1 s.2,ht⟩

variable [Fintype X] [Fintype Y] [DecidableEq I]

/-- Exact normalized record comparison by local complex unitary
matrices, in the ket convention. See normal_iff_entries for the sum. -/
def LU (L : J → I → K) (f : Phase I X) (g : Phase I Y) : Prop :=
  ∃ (U V : Gate (I → X) (I → Y)) (M N : J → Gate (X × X) (Y × Y)),
    NormalMaps (letters L) (letters L) (phase f) (phase g) U V M N

theorem lu_iff_equivalent :
    LU L f g ↔ Equivalent (letters L) (letters L) (phase f) (phase g) := by
  simp only [LU,Equivalent,normal_iff]

theorem realize_raw (h : RawRecord L f g) : LU L f g := by
  obtain ⟨u,v,e,hw⟩ := witness_iff_raw.mpr h
  exact lu_iff_equivalent.mpr hw.realize

theorem lu_iff_raw
    (hx : Function.Injective (fun x : I → X => fun j => Parity.read L j x))
    (hy : Function.Injective (fun x : I → Y => fun j => Parity.read L j x))
    (ho : ∀ j, Function.Surjective (Parity.read (X := X) L j)) :
    LU L f g ↔ RawRecord L f g :=
  lu_iff_equivalent.trans ((equivalent_iff (letters_separate hx) (letters_separate hy)
    (letters_onto ho)).trans witness_iff_raw)

theorem lu_iff_record (n : Normalized L) : LU L f g ↔ RecordEq L f g :=
  (lu_iff_raw (fun _ _ h => n.separates (congrFun h)) (fun _ _ h => n.separates (congrFun h))
    (normalized_onto n)).trans (raw_record_iff n)

variable [Nonempty J]

theorem lu_iff_bilateral (n : Normalized L) :
    LU L f g ↔ ∃ (Q : X ≃ₗ[K] Y) (b : I → Y) (A : Module.End K X),
      Bilateral L f (affine g Q.toLinearMap b) A :=
  (lu_iff_record n).trans record_iff_bilateral

theorem lu_of_affine (h : AffineEq L f g) : LU L f g :=
  realize_raw (record_of_affine h).raw

end PhasePrices.RecordUnitary
