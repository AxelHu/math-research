module
public import CommutingLifts.CollisionsReindex
public import CommutingLifts.CollisionsLocalLLT

/-!
# Subtuples of subtuples preserve words, attacks and all shifts
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions Cumulants.ColorTable Cumulants.Blocks
open MvPolynomial Matrix Equiv Finset
open scoped Classical

namespace Split

variable {K T V C L : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C]
    [LinearOrder L] [Fintype T] [Fintype V] [Fintype C] [Fintype L]
    [Field K]
    (g : Grid V C T) {s : ℕ} (p : T → Prop)

attribute [local instance high] regionEq


variable (q : T → Prop) (r : Subtype p → Prop) (hq : ∀ i, q i → p i)
    (hr : ∀ i : Subtype p, r i ↔ q i.val)

def flatten (hq : ∀ i, q i → p i) (hr : ∀ i : Subtype p, r i ↔ q i.val) :
    (part g p).Region r ≃ g.Region q where
  toFun x := ⟨x.val.val,(hr _).mp x.property⟩
  invFun x := ⟨⟨x.val,hq _ x.property⟩,(hr _).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def flatEdge (hq : ∀ i, q i → p i) (hr : ∀ i : Subtype p, r i ↔ q i.val) :
    Pairs (Subtype r) ≃ Pairs (Subtype q) where
  toFun x := ⟨(⟨x.val.1.val.val,(hr _).mp x.val.1.property⟩,
    ⟨x.val.2.val.val,(hr _).mp x.val.2.property⟩),x.property⟩
  invFun x := ⟨(⟨⟨x.val.1.val,hq _ x.val.1.property⟩,(hr _).mpr x.val.1.property⟩,
    ⟨⟨x.val.2.val,hq _ x.val.2.property⟩,(hr _).mpr x.val.2.property⟩),x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype T] [Fintype C] [Fintype V] [Fintype L] in
theorem flat_legal (w : g.Region q → L) :
    (part g p).legal (w ∘ flatten g p q r hq hr) ↔ g.legal w := by
  let e := flatten g p q r hq hr
  constructor
  · rintro ⟨a,b⟩
    refine ⟨fun i j h => ?_,fun i j h => ?_⟩
    · exact a (e.symm i) (e.symm j) ⟨Subtype.ext h.1,h.2⟩
    · exact b (e.symm i) (e.symm j) ⟨Subtype.ext h.1,h.2⟩
  · rintro ⟨a,b⟩
    exact ⟨fun i j h => a (e i) (e j) ⟨congrArg Subtype.val h.1,h.2⟩,
      fun i j h => b (e i) (e j) ⟨congrArg Subtype.val h.1,h.2⟩⟩

omit [Fintype T] [Fintype C] [Fintype L] in
theorem flat_inv (w : g.Region q → L) (d : Pairs (Subtype r)) :
    (part g p).localInv (w ∘ flatten g p q r hq hr) d =
      g.localInv w (flatEdge p q r hq hr d) := by
  let e := flatten g p q r hq hr
  apply Fintype.card_congr
  refine Equiv.subtypeEquiv (e.prodCongr e) (fun z => ?_)
  exact and_congr (original g p (forget d) z.1.val z.2.val) Iff.rfl

variable {g} (D : g.Setting s)
omit [Fintype L] in
theorem flat_count (w : g.Region q → L) :
    (restrict p D).count (w ∘ flatten g p q r hq hr) = D.count w := by
  refine Fintype.sum_equiv (flatEdge p q r hq hr) _ _ ?_
  intro d
  rw [flat_inv]
  rfl

end Split

end Collisions

end
end CommutingLifts
