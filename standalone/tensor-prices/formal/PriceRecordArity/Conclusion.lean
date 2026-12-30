module

public import PriceRecordArity.Action
public import PriceRecordArity.Three
public import PriceRecordArity.Two
public import PriceRecordUnitary.Link

/-! Arity classification of record states at the level of their full
normalized complex coefficient arrays. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordArity

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle PhasePrices.RecordUnitary Finset

universe u

variable {K : Type u} [Field K] {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]
  {X Y : Type u} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  {L : J → I → K} {f : Phase I X} {g : Phase I Y}

def value (R : Type*) [Fintype R] (f : Phase I X) (x : R → I → X) : UnitAddCircle :=
  f (∑ i, x i)

omit [Fintype R] [Fintype J] in
theorem separates (n : Normalized L) :
    Function.Injective (observations (R := R) (X := X) L) := by
  intro x y h
  exact funext fun i => n.separates fun j => congrFun (congrFun h j) i

omit [Fintype R] [Fintype J] in
theorem onto (n : Normalized L) (j : J) (c : R → X) :
    ∃ x, observations L x j = c := by
  choose x hx using fun i => normalized_onto n j (c i)
  exact ⟨x,funext hx⟩

variable [Fintype X] [Fintype Y] [DecidableEq I] [DecidableEq J]

/-- Single-copy comparison of the record state on the given set of
independent words. Each duplicated letter is the entire vector in R → X. -/
def LU (R : Type*) [Fintype R] [DecidableEq R] (L : J → I → K)
    (f : Phase I X) (g : Phase I Y) : Prop :=
  ∃ (U : R → Gate (I → X) (I → Y)) (M N : J → Gate (R → X) (R → Y)),
    Action (observations L) (observations L) (value R f) (value R g) U M N

theorem lu_iff_raw [DecidableEq R] (n : Normalized L) :
    LU R L f g ↔ Raw R L f g := by
  constructor
  · rintro ⟨U,M,N,h⟩
    have hg := action_iff.mp h
    obtain ⟨u,e,_,_,hw⟩ := hg.recover (separates n) (separates n) (onto n)
    exact ⟨u,e,hw⟩
  · rintro ⟨u,e,h⟩
    have hw : Witnesses (observations L) (observations L) (value R f) (value R g) u e := h
    obtain ⟨U,M,N,ht⟩ := hw.realize
    exact ⟨U,M,N,action_iff.mpr ht⟩

theorem one (n : Normalized L) :
    LU (Fin 1) L f g ↔ Nonempty (X ≃ₗ[K] Y) :=
  (lu_iff_raw n).trans (raw_one n)

theorem two (n : Normalized L) :
    LU (Fin 2) L f g ↔ RecordUnitary.LU L f g :=
  (lu_iff_raw n).trans ((raw_two n).trans (RecordUnitary.lu_iff_record n).symm)

variable [Nonempty J]

theorem two_bilateral (n : Normalized L) :
    LU (Fin 2) L f g ↔ ∃ (Q : X ≃ₗ[K] Y) (b : I → Y) (A : Module.End K X),
      Bilateral L f (affine g Q.toLinearMap b) A :=
  (two n).trans (RecordUnitary.lu_iff_bilateral n)

theorem many [Finite K] (n : Normalized L) {d : ℕ} (hd : 3 ≤ d) :
    LU (Fin d) L f g ↔ AffineEq L f g := by
  let _ : FiniteDimensional K X := Module.Finite.of_finite
  exact (lu_iff_raw n).trans (raw_many n hd)

theorem many_raw [Finite K] (n : Normalized L) {d : ℕ} (hd : 3 ≤ d) :
    LU (Fin d) L f g ↔ RawPhase L f g :=
  (many n hd).trans (raw_phase_iff n).symm

omit [Nonempty J] in
theorem one_same (L : J → I → K) (h : Normalized L) (f g : Phase I X) :
    LU (Fin 1) L f g :=
  (one h).mpr ⟨LinearEquiv.refl K X⟩

end PhasePrices.RecordArity
