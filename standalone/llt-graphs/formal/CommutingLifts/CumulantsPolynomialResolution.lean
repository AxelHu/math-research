module
public import CommutingLifts.CumulantsLocalDuality

/-!
# A common exponent and duality for triangular systems of partition modules
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Restrictions.System
open Chains Coordinate Matrix Cochains Coordinate.PowerBox
open scoped Classical

variable {s k n N : ℕ} {I K : Type*} [LinearOrder I] [Fintype I]
    [CommRing K] [IsDomain K] (F : System K s I)
attribute [local instance] ChainWeight.partType ChainWeight.cellType

theorem enough_powers : ∃ N : ℕ, ∀ j : Fin s, ∀ v : F.diagram.Vec (s+1),
    ∃ u, F.diagram.boundary s u = (MvPolynomial.X j ^ (N+1) : Pol K s) • v := by
  choose f hf using F.nilpotent
  let M := Finset.univ.sup f
  refine ⟨M,fun j v => ?_⟩
  have hm : f j ≤ M + 1 := le_trans (Finset.le_sup (f := f) (Finset.mem_univ j))
    (Nat.le_succ _)
  obtain ⟨u,hu⟩ := hf j s v (F.above_top (s+1) (by omega) _)
  refine ⟨(MvPolynomial.X j ^ (M+1-f j) : Pol K s) • u,?_⟩
  rw [map_smul,show F.diagram.boundary s u = _ from hu.symm,← mul_smul,← pow_add,
    Nat.sub_add_cancel hm]

def bound := F.enough_powers.choose

theorem polynomial_resolution : F.diagram.complex.Resolution (powers F.bound K s) where
  trunc v := F.above_top _ (Nat.lt_succ_self _) _
  exact i hi v hv := by
    obtain ⟨u,hu⟩ := F.exact i hi v hv
    exact ⟨u,hu.symm⟩
  kill j hj v := by
    simp only [powers,coords,dite_eq_left hj]
    exact F.enough_powers.choose_spec ⟨j,hj⟩ v

@[implicit_reducible] def slots (n : ℕ) : Fintype (F.diagram.slot n) :=
  inferInstanceAs (Fintype ((_: Cell (Part s) n) × I))

attribute [local instance] slots

theorem projective (n : ℕ) : Module.Projective (Pol K s) (F.diagram.Vec n) := by
  let : Module.Free (Pol K s) (F.diagram.Vec n) :=
    Module.Free.of_basis (Pi.basisFun (Pol K s) (F.diagram.slot n))
  infer_instance

attribute [local instance] projective
abbrev Total := F.diagram.complex.Coker s

def beforeCuts : Covector (Pol K s) F.diagram.Vec 0 →ₗ[K] Module.Dual K F.Total :=
  F.polynomial_resolution.dualMap

end Restrictions.System

end Cumulants

end
end CommutingLifts
