module

public import PriceRectangle.Support
public import PriceRectangle.Laws

/-! The actual permutation model for a rectangular record. The two whole
word stations supply arbitrary permutations of the two inputs. Even the
paired stations may initially use arbitrary permutations mixing both
letters. Affine maps are a conclusion under the normalized support
conditions. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Rectangle

open PhasePrices.Parity Module

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
  {U X Y Z : Type u} [AddCommGroup U] [Module K U]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z] {L : J → I → K}

def RawRecord (L : J → I → K) (f : Phase I X) (g : Phase I Y) : Prop :=
  ∃ (u v : (I → X) ≃ (I → Y)) (s : J → (X × X) ≃ (Y × Y)),
    (∀ j x y, s j (read L j x,read L j y) = (read L j (u x),read L j (v y))) ∧
    Correction L (fun x y => f (x+y) - g (u x + v y))

def RawPhase (L : J → I → K) (f : Phase I X) (g : Phase I Y) : Prop :=
  ∃ (u : (I → X) ≃ (I → Y)) (s : J → X ≃ Y) (h : J → X → UnitAddCircle),
    (∀ j x, s j (read L j x) = read L j (u x)) ∧
    ∀ x, f x - g (u x) = ∑ j, h j (read L j x)

variable {f : Phase I X} {g : Phase I Y}

def wordPerm (P : X ≃ₗ[K] Y) (t : I → Y) : (I → X) ≃ (I → Y) :=
  ((Equiv.refl I).arrowCongr P.toEquiv).trans (Equiv.addRight t)

omit [Fintype J] [Nonempty J] in
theorem read_wordPerm (P : X ≃ₗ[K] Y) (t : I → Y) (x : I → X) (j : J) :
    read L j (wordPerm P t x) = P (read L j x) + read L j t := by
  change read L j ((fun i => P.toLinearMap (x i)) + t) = _
  rw [map_add,read_linear]
  rfl

theorem raw_phase_iff (n : Normalized L) : RawPhase L f g ↔ AffineEq L f g := by
  constructor
  · rintro ⟨u,s,h,hs,he⟩
    obtain ⟨P,hP⟩ := n.affine u (fun j => ⟨s j,fun x => (hs j x).symm⟩)
    refine ⟨P,u 0,(cls_eq_iff _ _ _).mpr ⟨h,fun x => ?_⟩⟩
    rw [← he,hP x]
    rfl
  · rintro ⟨P,t,he⟩
    obtain ⟨h,hh⟩ := (cls_eq_iff _ _ _).mp he
    exact ⟨wordPerm P t,fun j => P.toEquiv.trans (Equiv.addRight (read L j t)),
      h,fun j x => (read_wordPerm P t x j).symm,hh⟩

omit [Nonempty J] in
theorem RecordEq.raw (h : RecordEq L f g) : RawRecord L f g := by
  obtain ⟨P,Q,b,h⟩ := h
  refine ⟨wordPerm P b,wordPerm Q 0,fun j =>
    (P.toEquiv.trans (Equiv.addRight (read L j b))).prodCongr Q.toEquiv,?_,?_⟩
  · intro j x y
    rw [read_wordPerm,read_wordPerm,map_zero,add_zero]
    rfl
  · have ht (x y : I → X) :
        wordPerm P b x + wordPerm Q 0 y = (P ∘ x) + (Q ∘ y) + b := by
      change (P ∘ x + b) + (Q ∘ y + 0) = _
      rw [add_zero,add_right_comm]
    simp only [ht]
    exact h

omit [Nonempty J] in
/-- The two coordinates of a paired letter cannot scramble the two
word maps. Fixing the opposite input at zero yields a local readout
function for each map separately. -/
theorem raw_record_iff (n : Normalized L) : RawRecord L f g ↔ RecordEq L f g := by
  refine ⟨?_,RecordEq.raw⟩
  rintro ⟨u,v,s,hs,h⟩
  have eu (j : J) : ∃ a : X → Y, ∀ w, read L j (u w) = a (read L j w) :=
    ⟨fun x => (s j (x,read L j (0 : I → X))).1,
      fun w => congrArg Prod.fst (hs j w 0).symm⟩
  have ev (j : J) : ∃ a : X → Y, ∀ w, read L j (v w) = a (read L j w) :=
    ⟨fun y => (s j (read L j (0 : I → X),y)).2,
      fun w => congrArg Prod.snd (hs j 0 w).symm⟩
  obtain ⟨P,hP⟩ := n.affine u eu
  obtain ⟨Q,hQ⟩ := n.affine v ev
  refine ⟨P,Q,u 0 + v 0,?_⟩
  have ht (x y : I → X) :
      u x + v y = (P ∘ x) + (Q ∘ y) + (u 0 + v 0) := by
    rw [hP x,hQ y,add_add_add_comm]
  have eq : record f g P.toLinearMap Q.toLinearMap (u 0 + v 0) =
      (fun x y => f (x+y) - g (u x+v y)) := by
    funext x y
    rw [ht x y]
    rfl
  rw [eq]
  exact h

theorem raw_phase_to_record (n : Normalized L) (h : RawPhase L f g) :
    RawRecord L f g :=
  (record_of_affine ((raw_phase_iff n).mp h)).raw

theorem raw_record_iff_bilateral (n : Normalized L) :
    RawRecord L f g ↔
      ∃ (Q : X ≃ₗ[K] Y) (b : I → Y) (A : End K X),
        Bilateral L f (affine g Q.toLinearMap b) A :=
  (raw_record_iff n).trans record_iff_bilateral

end PhasePrices.Rectangle
