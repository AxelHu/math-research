module

public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section

/-!
# The relation lattice of a finite question support

The support, the question alphabets and the player labels are arbitrary
finite sets. Characters are written additively here. Divisibility allows
extension from an unsaturated image of the incidence map.
-/

namespace OrderedPhases

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Descend to the image, then use divisibility to extend. -/
theorem extend [IsDivisibleBy A ℕ] (r : B →ₗ[ℤ] C) (g : B →ₗ[ℤ] A) (h : r.ker ≤ g.ker) :
    ∃ u : C →ₗ[ℤ] A, ∀ x, u (r x) = g x := by
  let v := r.ker.liftQ g h
  let w := v.comp r.quotKerEquivRange.symm.toLinearMap
  obtain ⟨u,hu⟩ := (Module.Baer.of_isDivisibleBy A).extension_property r.range.subtype
    (Submodule.subtype_injective _) w
  refine ⟨u, fun x => ?_⟩
  have he := DFunLike.congr_fun hu (⟨r x, x, rfl⟩ : r.range)
  change u (r x) = v (r.quotKerEquivRange.symm ⟨r x, _⟩) at he
  rw [r.quotKerEquivRange_symm_apply_image x ⟨x,rfl⟩] at he
  exact he

variable {X J D : Type*} [Fintype X]

/-- Evaluation of an additive character on an integer row vector. -/
def eval (q : X → A) : (X → ℤ) →ₗ[ℤ] A where
  toFun z := ∑ x, z x • q x
  map_add' z w := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a z := by
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.smul_sum,mul_smul]

theorem eval_apply (q : X → A) (z : X → ℤ) : eval q z = ∑ x, z x • q x := rfl

theorem eval_single [DecidableEq X] (q : X → A) (x : X) : eval q (Pi.single x 1) = q x := by
  rw [eval_apply,Finset.sum_eq_single x]
  · simp
  · intro y _ h
    rw [Pi.single_eq_of_ne h,zero_smul]
  · simp

theorem eval_generators [DecidableEq X] (g : (X → ℤ) →ₗ[ℤ] A) :
    eval (fun x => g (Pi.single x 1)) = g := by
  ext z
  exact eval_single (fun x => g (Pi.single x 1)) z

variable (L : J → X → D) [DecidableEq D]

/-- A pulse for the observed letter in each column. -/
def incidence (x : X) (j : J) : D → ℤ := Pi.single (L j x) 1

def relations : Submodule ℤ (X → ℤ) := LinearMap.ker (eval (incidence L))

theorem mem_relations (z : X → ℤ) :
    z ∈ relations L ↔ ∀ j s, ∑ x, (if L j x = s then z x else 0) = 0 := by
  rw [relations,LinearMap.mem_ker]
  simp only [funext_iff,eval_apply,Finset.sum_apply,Pi.smul_apply,incidence,
    Pi.single_apply,Pi.zero_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,eq_comm]

variable [Fintype J]

def Local (q : X → A) : Prop := ∃ h : J → D → A, ∀ x, q x = ∑ j, h j (L j x)

theorem local_iff [Fintype D] [IsDivisibleBy A ℕ] (q : X → A) :
    Local L q ↔ relations L ≤ (eval q).ker := by
  constructor
  · rintro ⟨h,hh⟩ z hz
    change eval (incidence L) z = 0 at hz
    rw [LinearMap.mem_ker]
    simp only [eval_apply,hh,Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : ∑ x, z x • incidence L x j = 0 := by
      simpa only [eval_apply,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using congrFun hz j
    have he := congrArg (eval (h j)) hj
    simpa only [map_sum,map_zsmul,map_zero,incidence,eval_single] using he
  intro h
  classical
  obtain ⟨g,hg⟩ := extend (eval (incidence L)) (eval q) h
  refine ⟨fun j s => g (Pi.single j (Pi.single s 1)),fun x => ?_⟩
  change q x = ∑ j, g (Pi.single j (incidence L x j))
  rw [← map_sum,Finset.univ_sum_single]
  simpa only [eval_single] using (hg (Pi.single x 1)).symm

end OrderedPhases
