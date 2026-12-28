module
public import CommutingLifts.CumulantsImageMaps
public import CommutingLifts.CollisionsDisplay

/-!
# Single pair restrictions over distinct diagram variables
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions MvPolynomial Matrix
open scoped Classical

namespace Bridge

variable {T : Type*} [LinearOrder T] {s : ℕ}

abbrev Edge (T : Type*) [LinearOrder T] := ColorTable.Pairs T

/-- The partition with a single two-element class when the colors differ. -/
abbrev merge (x y : Clr s) : Part s :=
  Setoid.ker (fun z => if z = x then y else z)

theorem merge_iff (x y i j : Clr s) :
    merge x y i j ↔ i = j ∨ i = x ∧ j = y ∨ i = y ∧ j = x := by
  change (if i = x then y else i) = (if j = x then y else j) ↔ _
  split_ifs <;> grind

abbrev onePair (c : T → Clr s) (e : Edge T) : Part s :=
  merge (c e.val.1) (c e.val.2)

def joins (c : T → Clr s) (π : Part s) (e : Edge T) := π (c e.val.1) (c e.val.2)

theorem pair_le {c : T → Clr s} {π : Part s} {e : Edge T} (h : joins c π e) :
    onePair c e ≤ π := by
  intro i j h'
  rcases (merge_iff _ _ i j).mp h' with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact π.refl _
  · exact h
  · exact π.symm h

theorem unique_pair {c : T → Clr s} (hc : Function.Injective c) (e f : Edge T) :
    joins c (onePair c e) f ↔ f = e := by
  unfold joins onePair
  rw [merge_iff]
  constructor
  · rintro (h|⟨ha,hb⟩|⟨ha,hb⟩)
    · exact (f.property.ne (hc h)).elim
    · exact Subtype.ext (Prod.ext (hc ha) (hc hb))
    · have hn := f.property
      rw [hc ha,hc hb] at hn
      exact (lt_asymm hn e.property).elim
  · rintro rfl
    exact Or.inr (Or.inl ⟨rfl,rfl⟩)

abbrev Internal (c : T → Clr s) (π : Part s) := {e : Edge T // joins c π e}

variable {K V C L : Type*}
    [LinearOrder V] [LinearOrder C] [LinearOrder L]
    [Fintype T] [Fintype V] [Fintype C] [Fintype L]
    [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    {g : Grid V C T} (D : g.Setting s) (A : Stock V L)


def power (i : g.Tableau A) (e : Edge T) := g.inv (A.read i.val) e - D.b e

def delta (K : Type*) [CommRing K] (e : Edge T) : MvPolynomial T K :=
  X e.val.1 - X e.val.2

def product (K : Type*) [CommRing K] (π : Part s) (n : Edge T → ℕ) : MvPolynomial T K :=
  ∏ e : Internal D.c π, delta K e.val ^ n e.val

omit [UniqueFactorizationMonoid K] in
theorem product_eq (hc : Function.Injective D.c) (π : Part s) (n : Edge T → ℕ) :
    ((g.tableData A D.c D.b D.ok).edges K).diff π ⊥ n = product D K π n := by
  let W := (g.tableData A D.c D.b D.ok).edges K
  unfold product
  change (∏ e, W.z e ^ W.lost π ⊥ e (n e)) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (joins D.c π)
    (fun e => W.z e ^ W.lost π ⊥ e (n e))]
  have h (e : Edge T) : Split π ⊥ (W.left e) (W.right e) ↔ joins D.c π e :=
    and_iff_left (fun a => e.property.ne (hc a))
  rw [show (∏ e : {e : Edge T // ¬joins D.c π e}, W.z e.val ^ W.lost π ⊥ e.val (n e.val)) = 1 by
    apply Finset.prod_eq_one
    intro e _
    unfold PairTable.Data.lost
    rw [ite_eq_right (fun a => e.property ((h _).mp a)),pow_zero],mul_one]
  apply Finset.prod_congr rfl
  intro e _
  unfold PairTable.Data.lost
  rw [ite_eq_left ((h _).mpr e.property)]
  rfl

omit [IsDomain K] [UniqueFactorizationMonoid K] in
theorem product_pair (hc : Function.Injective D.c) (e : Edge T) (n : Edge T → ℕ) :
    product D K (onePair D.c e) n = delta K e ^ n e := by
  let f : Internal D.c (onePair D.c e) := ⟨e,(unique_pair hc e e).mpr rfl⟩
  unfold product
  apply Fintype.prod_eq_single f
  intro t h
  exact (h (Subtype.ext ((unique_pair hc _ _).mp t.property))).elim

end Bridge

end Collisions

end
end CommutingLifts
