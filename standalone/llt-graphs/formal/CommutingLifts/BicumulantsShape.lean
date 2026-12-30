module
public import CommutingLifts.BicumulantsLine

/-!
# Actual subdiagrams and the two products of coordinate differences
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

/-- A Ferrers shape on two finite ordered axes. -/
structure Shape (B C H : Type*) [LE C] [LE H] where
  col : B → C
  row : B → H
  unique : ∀ {a b}, col a = col b → row a = row b → a = b
  lower : ∀ a i j, i ≤ col a → j ≤ row a → ∃ b, col b = i ∧ row b = j

namespace Shape
open Line
variable {B C H L M R : Type*} [LinearOrder C] [LinearOrder H] [Fintype C] [Fintype H]
  (S : Shape B C H) (c : C → L) (r : H → M)
  [CommRing R] (x : C → R) (y : H → R)

def packed : Packed B (L × M) where
  tag a := (c (S.col a),r (S.row a))
  pos a := (height c (S.col a),height r (S.row a))
  unique := by
    intro i j h1 h2
    exact S.unique (Line.unique c (congrArg Prod.fst h1) (congrArg Prod.fst h2))
      (Line.unique r (congrArg Prod.snd h1) (congrArg Prod.snd h2))
  lower := by
    intro j a ha
    obtain ⟨l,hl1,hl2,hl3⟩ := exists_le c (S.col j) a.1 ha.1
    obtain ⟨m,hm1,hm2,hm3⟩ := exists_le r (S.row j) a.2 ha.2
    obtain ⟨i,hi1,hi2⟩ := S.lower j l m hl3 hm3
    exact ⟨i,by simp only [hi1,hi2,hl1,hm1],by simp only [hi1,hi2,hl2,hm2]⟩

def board : Board B (L × M) R where
  toPacked := S.packed c r
  x t := params c x t.1
  y t := params r y t.2

@[simp] theorem at_x (i : B) : (S.board c r x y).X i = x (S.col i) :=
  at_height _ _ _

@[simp] theorem at_y (i : B) : (S.board c r x y).Y i = y (S.row i) :=
  at_height _ _ _

variable [Fintype B]

theorem formula :
    (S.board c r x y).denom =
      ∏ a, ((∏ i ∈ earlier c (S.col a), (x (S.col a) - x i)) *
        ∏ j ∈ earlier r (S.row a), (y (S.row a) - y j)) := by
  unfold Board.denom Packed.delta
  apply prod_congr rfl
  intro i _
  exact congrArg₂ (· * ·) (at_node c x (S.col i)) (at_node r y (S.row i))

end Shape

end Bicumulants

end
end CommutingLifts
