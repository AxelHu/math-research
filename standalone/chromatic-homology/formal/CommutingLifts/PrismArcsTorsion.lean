module
public import CommutingLifts.PrismArcsSaturate

/-!
# The entire torsion submodule of the closing equations for every ladder length
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PrismArcs

open Finset
open scoped Classical

open scoped nonZeroDivisors

variable {S : Type*} [CommRing S] {a b : S}

theorem firstKills (a b : S) (z : Residue a b) : a • z = 0 := by
  obtain ⟨x,rfl⟩ := (corner a b).mkQ_surjective z
  rw [← map_smul,smul_eq_mul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,
    corner,mem_both]
  exact ⟨x,0,by simp⟩

abbrev closing (a b : S) (n : ℕ) := (path a b n).board.Closed S

namespace RegularPair

variable (r : RegularPair a b)

include r in
theorem kill_overlap (n : ℕ) (z : overlap a b n) : a • z = 0 := by
  apply (r.model n).injective
  rw [map_smul,map_zero]
  funext i
  exact firstKills _ _ _

include r in
theorem exactly (n : ℕ) :
    ((path a b n).board.realize S).range = Submodule.torsion S (closing a b n) := by
  refine le_antisymm ?_ ((path a b n).board.capture S (fun c => Board.sat_path a b c n))
  rintro z ⟨w,rfl⟩
  rw [Submodule.mem_torsion_iff]
  have ha : a ∈ S⁰ := mem_nonZeroDivisors_iff_left.mpr r.first
  refine ⟨⟨a,ha⟩,?_⟩
  rw [Submonoid.smul_def,← map_smul]
  exact (congrArg ((path a b n).board.realize S) (r.kill_overlap n w)).trans (map_zero _)

def torsionModel (r : RegularPair a b) (n : ℕ) :
    Submodule.torsion S (closing a b n) ≃ₗ[S] (Fin (terms n) → Residue a b) :=
  (LinearEquiv.ofEq _ _ (r.exactly n).symm).trans
    ((LinearEquiv.ofInjective _ ((path a b n).board.realize_injective S)).symm.trans (r.model n))

end RegularPair

open Polynomial

/-- Two independent axes over *any* coefficient ring, including ℤ.
The quotient is taken after n open steps with a single returning step.
This is the ungraded torsion formula, without inverting a parameter. -/
def integralLadder (k : Type*) [CommRing k] (n : ℕ) :
    Submodule.torsion k[X][X] (closing (X : k[X][X]) (C X) n) ≃ₗ[k[X][X]]
      (Fin (terms n) → Residue (X : k[X][X]) (C X)) :=
  (axesRegular k).torsionModel n

end PrismArcs

end
end CommutingLifts
