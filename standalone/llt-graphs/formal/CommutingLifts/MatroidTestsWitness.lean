module
public import CommutingLifts.MatroidTestsRookRealization
public import CommutingLifts.MatroidTestsPairCounts
public import CommutingLifts.MatroidTestsForced

/-!
# The completed transversal as an actual placed LLT cube in any component order
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Polynomial Cube Cube.Vertex PairsAt Collisions

namespace Groups.Completion

variable {s d n : ℕ} {A : Graphic s d} {x : Fin n → Edge s}
    (Z : Completion A x) (o : OrderCode s)

theorem orient (i : Z.Slot) :
    ∃ a b : Clr s, o a < o b ∧ s(a,b) = i.val := by
  have hi := Z.inside i.prop
  rw [A.ground] at hi
  generalize i.val = e at hi ⊢
  induction e using Sym2.inductionOn with
  | mk a b =>
    rcases lt_or_gt_of_ne (o.injective.ne (edge_mem _ _ _ |>.mp hi).1) with h|h
    · exact ⟨a,b,h,rfl⟩
    · exact ⟨b,a,h,Sym2.eq_swap⟩

def layout : PairsAt o Z.Slot where
  a i := (Z.orient o i).choose
  b i := (Z.orient o i).choose_spec.choose
  ordered i := (Z.orient o i).choose_spec.choose_spec.1

theorem identifies : (Z.layout o).edge = Subtype.val :=
  funext fun i => (Z.orient o i).choose_spec.choose_spec.2

def witness (T : Groups s n) (hx : T.transversal x) :
    Placed ((Z.layout o).tuple Z.toggle)
      (Rooks.regular (Pieces s Z.Slot) ℚ) o.symm T :=
  (Z.layout o).placed Z.toggle T (by rw [Z.identifies]; exact hx)

theorem weighted (m : ℕ) (w : Pieces s Z.Slot → Fin m) :
    difference (fun u => A.weight (((Z.layout o).strip Z.toggle u).setting o) w) =
      if descents w = univ then (X-1)^(n-height A x) else 0 := by
  refine Eq.trans (congrArg difference (funext fun u =>
    (Z.layout o).weighted Z.toggle A.toOnPairs u w)) ?_
  rw [Z.identifies]
  exact Z.select (descents w)

end Groups.Completion

end MatroidTests

end
end CommutingLifts
