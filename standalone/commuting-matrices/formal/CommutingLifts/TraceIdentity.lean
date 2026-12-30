module
public import CommutingLifts.Families
public import CommutingLifts.SixEdges

/-!
# The trace identity in characteristic two
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

def label (A X : Triple I K) : Labeling I K
  | .a => A.1
  | .b => A.2.1
  | .c => A.2.2
  | .x => X.1
  | .y => X.2.1
  | .z => X.2.2

omit [LinearOrder I] in
lemma label_compatible [CharP K 2] {A X : Triple I K}
    (hA : IsCommuting A) (hX : tangent A X = 0) : Compatible (label A X) := by
  have p := congrArg Prod.fst hX
  have q := congrArg (fun u => u.2.1) hX
  have r := congrArg (fun u => u.2.2) hX
  refine ⟨⟨?_,r⟩,⟨?_,p⟩,⟨?_,q⟩⟩
  · exact sum_of_eq hA.2.2.eq
  · exact sum_of_eq hA.1.eq
  · exact sum_of_eq hA.2.1.eq

/-- The unordered pairs of intermediate indices in the carry are
exactly the two cyclic orbits left in the boundary. -/
lemma boundary_as_trace (A X : Triple I K) :
    (Certificate.boundary.map (Tile.orbit (label A X))).sum =
      pair (obstruction A) (sqTriple X) := by
  simp only [Certificate.boundary,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,Tile.orbit,Tile.value,turn,Function.comp_apply,Edge.next,label,walk_carry,
    pair,obstruction,sqTriple,defect,add_mul,trace_add]
  ac_rfl

/-- Trace identity for an arbitrary commuting triple and an arbitrary
tangent vector. The entries of the vector need not commute with one another. -/
theorem trace_identity [CharP K 2] {A X : Triple I K}
    (hA : IsCommuting A) (hX : tangent A X = 0) :
    pair (obstruction A) (sqTriple X) = 0 := by
  rw [← boundary_as_trace]
  exact Certificate.boundary_zero _ (label_compatible hA hX)

end
end CommutingLifts
