module
public import PriceFrame.Labels

@[expose] public section

/-!
# Two extensions of the common quotient

The two extensions read the same block of physical frequencies in
different bases. Their agreement on each side through the current
level follows by membership of the row difference in the scalar code.
A larger code at a level is allowed, for instance the whole space at
a final level reserved for arbitrary factors.
-/

namespace PhasePrices.Frame

noncomputable section
open Finset Module Submodule

open PhasePrices.Transfer
open scoped Matrix

variable {I D F : Type} {J W X : Type*} [LinearOrder I] [Fintype I] [Field F]
    [LinearOrder J] [Fintype J] [AddCommGroup W] [Fintype W] [AddCommGroup X] [Fintype X]

def scalar (e : Dual W ≃+ (D → F)) (x : X ≃+ (I → W)) (ψ : Dual X) (d : D) (i : I) :=
  e (modes x ψ i) d

def Wires (M : (Matrix I I F)ˣ) (e : Dual W ≃+ (D → F)) (x y : X ≃+ (I → W)) : Prop :=
  ∀ ψ d, scalar e x ψ d = scalar e y ψ d ᵥ* M.val

variable {M : (Matrix I I F)ˣ} {t : I → J}
    {R : ∀ j, Submodule F (↥(band t j) → F)}
    (P : ∀ j, Cut (R j))

abbrev kept (j : J) := (P j).Q

def read (e : Dual W ≃+ (D → F)) (x : X ≃+ (I → W)) (j : J) :
    Dual X →+ (P j).Label D :=
  ((P j).project e).comp (AddMonoidHom.pi (fun i : (P j).Q => modeHom x i.val.val))

lemma read_self (e : Dual W ≃+ (D → F)) (x : X ≃+ (I → W)) (j : J)
    (χ : ↥(kept P j) → Dual W)
    (ψ : Dual (↥((kept P j)ᶜ : Finset (band t j)) → W)) :
    read P e x j (pull (grouped (kept P) x) j (puncturedDual (χ,ψ))) =
      (P j).project e χ :=
  congrArg ((P j).project e) (funext (modes_inside (kept P) x j χ ψ))

lemma read_different (e : Dual W ≃+ (D → F)) (x : X ≃+ (I → W)) {j k : J} (h : j ≠ k)
    (χ : Dual (Grouped (kept P) W k)) :
    read P e x j (pull (grouped (kept P) x) k χ) = 0 := by
  refine (congrArg ((P j).project e) ?_).trans (map_zero _)
  funext i
  exact modes_outside (kept P) x k χ ((mem_filter.mp i.val.property).2.trans_ne h)

variable {e : Dual W ≃+ (D → F)} {x y : X ≃+ (I → W)}
    (hw : Wires M e x y) (hr : ∀ j, relations M t j ≤ R j)

include hw hr in
omit [Fintype J] in
theorem read_eq (j : J) (ψ : Dual X)
    (h : (∀ i ∉ through t j, modes x ψ i = 0) ∨
         (∀ i ∉ through t j, modes y ψ i = 0)) :
    read P e x j ψ = read P e y j ψ := by
  funext d
  apply (Submodule.Quotient.eq _).mpr
  have hx : (∀ i ∉ through t j, scalar e x ψ d i = 0) ∨
            (∀ i ∉ through t j, scalar e y ψ d i = 0) := by
    rcases h with h | h
    · exact Or.inl fun i hi => by simp [scalar, h i hi]
    exact Or.inr fun i hi => by simp [scalar, h i hi]
  exact mem_map.mpr ⟨_,hr j (mem_map.mpr ⟨_,diff_mem M _ _ _ (hw ψ d) hx,rfl⟩),rfl⟩

include hw hr in
lemma read_first {j k : J} (h : k ≤ j) (χ : Dual (Grouped (kept P) W k)) :
    read P e x j (pull (grouped (kept P) x) k χ) =
    read P e y j (pull (grouped (kept P) x) k χ) :=
  read_eq P hw hr j _ (Or.inl fun _ hi =>
    modes_outside _ _ _ _ (fun he => hi (mem_filter.mpr ⟨mem_univ _,he.le.trans h⟩)))

include hw hr in
lemma read_second {j k : J} (h : k ≤ j) (χ : Dual (Grouped (kept P) W k)) :
    read P e x j (pull (grouped (kept P) y) k χ) =
    read P e y j (pull (grouped (kept P) y) k χ) :=
  read_eq P hw hr j _ (Or.inr fun _ hi =>
    modes_outside _ _ _ _ (fun he => hi (mem_filter.mpr ⟨mem_univ _,he.le.trans h⟩)))

/-- Quotient extensions in the two coordinate frames. The left map
kills the later right frequencies, and conversely. -/
def projections (hw : Wires M e x y) (hr : ∀ j, relations M t j ≤ R j) :
    Projections (pull (grouped (kept P) x)) (pull (grouped (kept P) y))
      (fun j => (P j).Label D) where
  left := read P e y
  right := read P e x
  earlier := by
    intro j k h a b
    rw [map_add, map_add, ← read_first P hw hr h.le a, read_second P hw hr h.le b,
      read_different P e x h.ne' a, read_different P e y h.ne' b, add_zero]
    exact ⟨rfl,rfl⟩
  agree := by
    intro j a b
    rw [map_add, map_add, read_first P hw hr le_rfl a, read_second P hw hr le_rfl b]
  later := by
    intro j k h a b
    exact ⟨read_different P e y h.ne b,read_different P e x h.ne a⟩

variable [DecidableEq (Dual W)] [∀ j, DecidableEq ((P j).Label D)]

def codes (hw : Wires M e x y) (hr : ∀ j, relations M t j ≤ R j) (j : J) :
    Code ((projections P hw hr).p j) ((projections P hw hr).q j) :=
  (P j).code e (fun a b =>
    (read_first P hw hr le_rfl _).symm.trans (read_self P e x j a b)) (read_self P e y j)

include hw hr in
lemma codes_card (j : J) : (codes P hw hr j).A.card = (P j).left.card := rfl

end
end PhasePrices.Frame
