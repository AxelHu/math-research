module
public import CommutingLifts.CumulantsLeadingIdeal

/-!
# The actual filtration of the presented quotient in the common basis order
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


/-- Filter the one-block dual by initial intervals of the common basis. -/
def filtration (S : Set I) : Submodule (Pol K s) F.Presented where
  carrier := {z | ∃ a : Forms K s I, (∀ j, j ∉ S → a (Pi.single j 1) = 0) ∧
    Submodule.Quotient.mk a = z}
  zero_mem' := ⟨0,fun _ _ => rfl,rfl⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b,fun j h => by rw [LinearMap.add_apply,ha j h,hb j h,add_zero],rfl⟩
  smul_mem' := by
    rintro r _ ⟨a,ha,rfl⟩
    exact ⟨r • a,fun j h => by rw [LinearMap.smul_apply,ha j h,smul_zero],rfl⟩

omit [IsDomain K] in
theorem filtration_mono : Monotone F.filtration := by
  rintro S T h _ ⟨a,ha,rfl⟩
  exact ⟨a,fun j hj => ha j (mt (@h j) hj),rfl⟩

omit [IsDomain K] in
theorem ends : F.filtration ∅ = ⊥ ∧ F.filtration Set.univ = ⊤ := by
  constructor
  · apply bot_unique
    rintro _ ⟨a,ha,rfl⟩
    have he : a = 0 := by
      apply LinearMap.ext
      intro x
      have hx : ∑ j, x j • Pi.single j (1 : Pol K s) = x := by
        simp only [← Pi.single_smul,smul_eq_mul,mul_one,Finset.univ_sum_single]
      rw [LinearMap.zero_apply,← hx,map_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [map_smul,ha j (by simp),smul_zero]
    rw [he]
    exact Submodule.zero_mem _
  · apply top_unique
    intro z _
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨a,fun j hj => (hj (Set.mem_univ j)).elim,rfl⟩

def leadForm : Pol K s →ₗ[Pol K s] Forms K s I :=
  LinearMap.toSpanSingleton _ _ (LinearMap.proj i)

omit [IsDomain K] [Fintype I] in
theorem leadForm_at (r : Pol K s) (j : I) :
    leadForm i r (Pi.single j 1) = if i = j then r else 0 := by
  change r * (Pi.single j 1 : I → Pol K s) i = _
  by_cases h : i = j
  · subst j
    rw [Pi.single_eq_same,mul_one,ite_eq_left rfl]
  · rw [Pi.single_eq_of_ne h,mul_zero,ite_eq_right h]

def generator : Pol K s →ₗ[Pol K s] F.Presented := F.relations.mkQ.comp (leadForm i)

omit [IsDomain K] in
theorem generator_mem (r : Pol K s) : F.generator i r ∈ F.filtration (Set.Iic i) := by
  refine ⟨leadForm i r,fun j hj => ?_,rfl⟩
  have hn : i ≠ j := by rintro rfl; exact hj (le_refl _)
  rw [leadForm_at,ite_eq_right hn]

def leadingMap : Pol K s →ₗ[Pol K s] F.Presented ⧸ F.filtration (Set.Iio i) :=
  (F.filtration (Set.Iio i)).mkQ.comp (F.generator i)

omit [IsDomain K] in
theorem reduce_form (a : Forms K s I) (ha : Prefix i a) :
    Submodule.Quotient.mk a - F.generator i (a (Pi.single i 1)) ∈ F.filtration (Set.Iio i) := by
  refine ⟨a - leadForm i (a (Pi.single i 1)),fun j hj => ?_,rfl⟩
  rw [LinearMap.sub_apply,leadForm_at]
  rcases (le_of_not_gt (show ¬ j < i from hj)).eq_or_lt with hj|hj
  · subst j; rw [ite_eq_left rfl,sub_self]
  · rw [ite_eq_right hj.ne,ha j hj,sub_self]

end Restrictions.System

end Cumulants

end
end CommutingLifts
