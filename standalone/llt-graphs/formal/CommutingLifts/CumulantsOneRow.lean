module
public import CommutingLifts.CumulantsDirectGrades

/-!
# A rank-one diagram proves finite freeness of the cut rings over a PID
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


/-- The diagram of the individual diagonal coordinate. -/
def row : System K s (Fin 1) where
  T b a h := Matrix.of fun _ _ => F.T b a h i i
  unit a := by
    apply Matrix.ext
    intro x y
    rw [of_apply,F.unit,Matrix.one_apply_eq,Subsingleton.elim y x,Matrix.one_apply_eq]
  comp b a c h g := by
    apply Matrix.ext
    intro x y
    rw [Matrix.mul_apply,Fintype.sum_unique,of_apply,of_apply,of_apply,F.diag_product i b a c h g]
  lower _ _ _ := fun j k hj => (lt_irrefl j (by
    change j < k at hj; rwa [Subsingleton.elim k j] at hj)).elim
  diag b a h _ := F.diag b a h i

def rowWeight (w : Part s → I → ℕ) (π : Part s) (_ : Fin 1) := w π i

omit [IsDomain K] in
theorem row_graded (w : Part s → I → ℕ) (h : F.Graded w) :
    (F.row i).Graded (rowWeight i w) := fun b a hab _ _ => h b a hab i i

variable (G : System K s (Fin 1))

omit [IsDomain K] in
theorem one_generator : Function.Surjective (G.generator 0) := by
  intro z
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have he : leadForm 0 (a (Pi.single 0 1)) = a := by
    apply LinearMap.ext
    intro v
    have hv : v 0 • (Pi.single 0 1 : Fin 1 → Pol K s) = v := by
      funext k
      rw [Subsingleton.elim k 0,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
    change a (Pi.single 0 1) * v 0 = a v
    conv => rhs; rw [← hv,map_smul,smul_eq_mul]
    rw [mul_comm]
  refine ⟨a (Pi.single 0 1),?_⟩
  rw [generator,LinearMap.comp_apply,he]
  rfl

theorem row_kernel : (G.generator 0).ker = G.cutIdeal 0 := by
  have he : Set.Iio (0 : Fin 1) = ∅ :=
    Set.eq_empty_of_forall_notMem fun k hk => (Fin.not_lt_zero k) hk
  rw [← G.leading_kernel]
  apply Submodule.ext
  intro r
  change G.generator 0 r = 0 ↔
    Submodule.Quotient.mk (p := G.filtration (Set.Iio 0)) (G.generator 0 r) = 0
  rw [Submodule.Quotient.mk_eq_zero,he,G.ends.1,Submodule.mem_bot]

def rowEquiv : (Pol K s ⧸ F.cutIdeal i) ≃ₗ[Pol K s] (F.row i).Presented :=
  let e : (F.row i).cutIdeal 0 = F.cutIdeal i := rfl
  (Submodule.quotEquivOfEq _ _ (e.symm.trans ((F.row i).row_kernel.symm))).trans
    (((F.row i).generator 0).quotKerEquivOfSurjective (F.row i).one_generator)

theorem cut_free [IsPrincipalIdealRing K] (w : Part s → I → ℕ) (h : F.Graded w) :
    Module.Finite K (Pol K s ⧸ F.cutIdeal i) ∧ Module.Free K (Pol K s ⧸ F.cutIdeal i) := by
  obtain ⟨hf,hg⟩ := (F.row i).finite_free_dual _ (F.row_graded i w h)
  let e := (F.rowEquiv i).symm.restrictScalars K
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, Module.Free.of_equiv e⟩

end Restrictions.System

end Cumulants

end
end CommutingLifts
