module
public import CommutingLifts.MatroidTestsRookOrigin

/-!
# A graph comparison on the actual pair flags of rook tuples
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Collisions Collisions.Regular Collisions.Labelled Collisions.Motion
open Restrictions Stock Equiv MvPolynomial
namespace Rooks

variable {s n : ℕ} {V : Type} {K : Type*} [Fintype V] [Field K]
    (R : Rooks s V) (o : OrderCode s)

variable (ot : Function.Surjective R.tag) (e : Bridge.Edge (Fin (s+1)))

theorem edge_id : (R.label o ot).edge e = e := by
  rw [Labelled.edge, dite_eq_left (show (R.label o ot).name e.val.1 <
    (R.label o ot).name e.val.2 from e.prop)]
  rfl

def meets (i j : V) :=
  R.level i = R.level j ∧ R.before o i j ∧ s(R.tag i,R.tag j) = key o e

theorem pair_graph (i j : V) :
    (R.g o).graph (Setoid.comap (R.label o ot).fresh.c
      (Bridge.onePair (R.label o ot).fresh.c e)) i j ↔ R.meets o e i j := by
  let c : Fin (s+1) → Clr (Fintype.card (Fin (s+1))) := (R.label o ot).fresh.c
  have hi : Function.Injective c := separate_inj (R.label o ot).base
  erw [Grid.graph, R.attack]
  change (_ ∧ _) ∧ Bridge.merge (c e.val.1) (c e.val.2) (c (o (R.tag i))) (c (o (R.tag j))) ↔ _
  erw [Bridge.merge_iff, meets, key, Sym2.eq_iff]
  simp only [hi.eq_iff, o.injective.eq_iff, o.eq_symm_apply]
  by_cases he : R.tag i = R.tag j
  · have hh : ¬ R.before o i j := by simp [before, he]
    simp [hh]
  tauto

/-- The complete definition of the embedded level in common labelled
polynomial coordinates. No reference to a graded character is necessary. -/
theorem flag_iff (j : ℕ) (v : Std V → K) :
    v ∈ (R.label o ot).filtration K e j ↔
      ∃ f : Std V → MvPolynomial V K, (standard (R.skew o).Cell).Spl (R.meets o e) f ∧
        (rename (o ∘ R.tag)) ∘ f = Filtered.lift (Bridge.delta K e) j v := by
  let A := R.label o ot
  have hc := separate_inj A.base
  erw [Labelled.filtration, R.edge_id, Bridge.flag_test _ _ hc A.onto,
    Bridge.member _ _ hc, R.unit, one_smul, Grid.Setting.image_iff _ _ _ A.onto]
  apply exists_congr
  intro f
  have he := funext fun i => funext fun l => propext (R.pair_graph o ot e i l)
  have hp : A.grid.project (standard A.V) f = (rename (o ∘ R.tag)) ∘ f :=
    funext (R.project o f)
  erw [he, hp]
  rfl

end Rooks

end MatroidTests

end
end CommutingLifts
