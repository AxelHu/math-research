module

public import PriceRectangle.Raw

/-! Several copies of each letter. Every site has its own permutation
and its own phase. The number of copies may vary with the readout.
Only one site per letter needs to carry a phase in the realization. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Rectangle

open PhasePrices.Parity Module

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
  {U X Y Z : Type u} [AddCommGroup U] [Module K U]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable (C : J → Type*) [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)]
  {f : Phase I X} {g : Phase I Y}

def RepeatedPhase (L : J → I → K) (f : Phase I X) (g : Phase I Y) : Prop :=
  ∃ (u : (I → X) ≃ (I → Y)) (s : ∀ j, C j → X ≃ Y)
    (h : ∀ j, C j → X → UnitAddCircle),
    (∀ j k x, s j k (read L j x) = read L j (u x)) ∧
    ∀ x, f x - g (u x) = ∑ j, ∑ k, h j k (read L j x)

def RepeatedRecord (L : J → I → K) (f : Phase I X) (g : Phase I Y) : Prop :=
  ∃ (u v : (I → X) ≃ (I → Y)) (s : ∀ j, C j → (X × X) ≃ (Y × Y))
    (a c : Phase I X) (h : ∀ j, C j → X → X → UnitAddCircle),
    (∀ j k x y, s j k (read L j x,read L j y) = (read L j (u x),read L j (v y))) ∧
    ∀ x y, f (x+y) - g (u x + v y) =
      a x + c y + ∑ j, ∑ k, h j k (read L j x) (read L j y)

omit [Nonempty J] in
theorem repeated_phase_iff : RepeatedPhase C L f g ↔ RawPhase L f g := by
  classical
  let k (j : J) := Classical.arbitrary (C j)
  constructor
  · rintro ⟨u,s,h,hs,he⟩
    exact ⟨u,fun j => s j (k j),fun j a => ∑ t, h j t a,fun j => hs j (k j),he⟩
  · rintro ⟨u,s,h,hs,he⟩
    refine ⟨u,fun j _ => s j,fun j t a => if t = k j then h j a else 0,
      fun j _ => hs j,fun x => ?_⟩
    simp [he]

omit [Nonempty J] in
theorem repeated_record_iff : RepeatedRecord C L f g ↔ RawRecord L f g := by
  classical
  let k (j : J) := Classical.arbitrary (C j)
  constructor
  · rintro ⟨u,v,s,a,c,h,hs,he⟩
    exact ⟨u,v,fun j => s j (k j),fun j => hs j (k j),a,c,fun j x y => ∑ t, h j t x y,he⟩
  · rintro ⟨u,v,s,hs,a,c,h,he⟩
    refine ⟨u,v,fun j _ => s j,a,c,fun j t x y => if t = k j then h j x y else 0,
      fun j _ => hs j,fun x y => ?_⟩
    simp [he]

theorem repeated_record_iff_bilateral (n : Normalized L) :
    RepeatedRecord C L f g ↔
      ∃ (Q : X ≃ₗ[K] Y) (b : I → Y) (A : End K X),
        Bilateral L f (affine g Q.toLinearMap b) A :=
  (repeated_record_iff C).trans (raw_record_iff_bilateral n)

theorem repeated_phase_to_record (D : J → Type*) [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]
    (n : Normalized L) (e : RepeatedPhase C L f g) :
    RepeatedRecord D L f g :=
  (repeated_record_iff D).mpr (raw_phase_to_record n ((repeated_phase_iff C).mp e))

end PhasePrices.Rectangle
