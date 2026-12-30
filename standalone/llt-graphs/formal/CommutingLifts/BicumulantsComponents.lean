module
public import CommutingLifts.BicumulantsPlacement

/-!
# The graded trace of a single component from its apolar inverse
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Fibres AddMonoidAlgebra
namespace Packed

variable {B G K : Type*} [Fintype B] (D : Packed B G) (i : G)

abbrev Choices (i : G) := Perm (Piece D.tag i)

def plain (u : Piece D.tag i → Bi) : Word (Piece D.tag i) Unit := ⟨fun _ => (),u⟩

theorem plain_top (u v : Piece D.tag i → Bi) :
    (D.diagram i).blank.top (D.plain i u) (D.plain i v) =
      apolar (D.inside i) u v := by
  rw [Board.top,ite_eq_left (show (D.plain i v).whereTo = (D.plain i u).whereTo from rfl)]
  apply sum_congr rfl
  intro g _
  simp [plain,Word.plus,diagram,blank]

variable [Field K] (r c : D.Table)
abbrev Inverses (K : Type*) := ∀ i, Matrix (D.Choices i) (D.Choices i) K

def localDiagonal (U : D.Inverses K) (g j : D.Choices i) : K :=
  ∑ k, U i j k * (apolar (D.inside i) (r i k) (c i j ∘ g.symm) : K)

theorem card_perms (X : Type*) [Fintype X] :
    Nat.card (Perm X) = Fintype.card (Perm X) := Nat.card_eq_fintype_card

theorem diagram_trace [CharZero K] (U : D.Inverses K)
    (h : U i * D.atom K r c i = 1) (g : D.Choices i) :
    (D.diagram i).gradedTrace K g =
      ∑ j : D.Choices i, single (∑ b, c i j b) (D.localDiagonal i r c U g j) := by
  let x := D.plain i ∘ r i
  let y := D.plain i ∘ c i
  have he : U i * (.of fun k j => ((D.diagram i).blank.top (x k) (y j) : K)) = 1 := by
    simp only [x,y,Function.comp_apply,plain_top]
    exact h
  have hc : Fintype.card (D.Choices i) = Nat.card (Perm (Piece D.tag i)) :=
    Nat.card_eq_fintype_card.symm
  rw [(D.diagram i).trace_formula x y _ he (hc.trans (card_perms _)) g]
  apply sum_congr rfl
  intro j _
  apply congrArg (single (∑ b, c i j b))
  apply sum_congr rfl
  intro k _
  change U i j k * ((D.diagram i).blank.top (D.plain i (r i k))
    (D.plain i (c i j ∘ g.symm)) : K) = _
  rw [plain_top]

end Packed

end Bicumulants

end
end CommutingLifts
