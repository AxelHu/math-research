module
public import CommutingLifts.CumulantsFlag

/-!
# The successive quotients are cyclic with precisely the diagonal cut ideals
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

attribute [local instance] slots projective

variable (i : I)


omit [IsDomain K] in
theorem cutIdeal_le : F.cutIdeal i ≤ (F.leadingMap i).ker := by
  apply Ideal.span_le.mpr
  rintro _ ⟨π,hπ,rfl⟩
  let a : Forms K s I := (LinearMap.proj i).comp (F.T ⊤ π le_top).mulVecLin
  have h (j : I) : a (Pi.single j 1) = F.T ⊤ π le_top i j := by
    rw [show a (Pi.single j 1) = (F.T ⊤ π le_top *ᵥ Pi.single j 1) i from rfl,
      mulVec_single_one]
    rfl
  have hp : Prefix i a := fun j hj => (h j).trans (F.lower _ _ _ hj)
  have hn : π ≠ ⊤ := by
    rintro rfl
    rw [ChainWeight.one_block] at hπ
    contradiction
  have h0 : Submodule.Quotient.mk a = (0 : F.Presented) :=
    (Submodule.Quotient.mk_eq_zero _).mpr (F.at_pair π hn (LinearMap.proj i))
  have hz := F.reduce_form i a hp
  rw [h0,zero_sub,Submodule.neg_mem_iff,h] at hz
  exact (Submodule.Quotient.mk_eq_zero _).mpr hz

theorem leading_kernel : (F.leadingMap i).ker = F.cutIdeal i := by
  apply le_antisymm _ (F.cutIdeal_le i)
  intro r hr
  obtain ⟨a,ha,he⟩ := (Submodule.Quotient.mk_eq_zero (F.filtration (Set.Iio i))
    (x := F.generator i r)).mp hr
  have hrel : leadForm i r - a ∈ F.relations :=
    (Submodule.Quotient.eq _).mp he.symm
  have hp : Prefix i (leadForm i r - a) := by
    intro j hj
    rw [LinearMap.sub_apply,leadForm_at,ite_eq_right hj.ne,ha j (not_lt_of_ge hj.le),sub_self]
  have hm := F.leading_relation i hp hrel
  rwa [LinearMap.sub_apply,leadForm_at,ite_eq_left rfl,ha i (lt_irrefl _),sub_zero] at hm

def layer := (F.filtration (Set.Iic i)).map (F.filtration (Set.Iio i)).mkQ

omit [IsDomain K] in
theorem leading_range : (F.leadingMap i).range = F.layer i := by
  apply le_antisymm
  · rintro _ ⟨r,rfl⟩
    exact ⟨_,F.generator_mem i r,rfl⟩
  · rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
    have hp : Prefix i a := fun _ hj => ha _ (not_le_of_gt hj)
    exact ⟨a (Pi.single i 1),((Submodule.Quotient.eq _).mpr (F.reduce_form i a hp)).symm⟩

/-- One quotient of the filtration is a cyclic module with exactly the
diagonal ideal of cuts as annihilator. -/
def layerEquiv : (Pol K s ⧸ F.cutIdeal i) ≃ₗ[Pol K s] F.layer i :=
  ((Submodule.quotEquivOfEq _ _ (F.leading_kernel i).symm).trans
    (F.leadingMap i).quotKerEquivRange).trans (LinearEquiv.ofEq _ _ (F.leading_range i))

theorem layerEquiv_mk (r : Pol K s) :
    (F.layerEquiv i (Submodule.Quotient.mk r)).val = F.leadingMap i r := rfl

end Restrictions.System

end Cumulants

end
end CommutingLifts
