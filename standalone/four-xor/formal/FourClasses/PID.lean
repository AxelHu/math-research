module

public import FourClasses.Cyclic
public import Mathlib.Algebra.Module.PID

@[expose] public section

/-!
# Finite modules over an infinite principal ideal domain

The finite torsion decomposition gives a sum of cyclic-image
endomorphisms. We use the sum rather than a chosen normal form.
-/

noncomputable section
namespace FourClasses

universe u

theorem pid_cover (R : Type u) (M : Type*) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Infinite R] [AddCommGroup M] [Module R M] [Finite M] :
    ∃ (ι : Type u) (_ : Fintype ι) (f : ι → M →ₗ[R] M),
      (∀ i, ∃ v, ∀ x, ∃ r : R, f i x = r • v) ∧ (∀ x, ∑ i, f i x = x) := by
  classical
  have htor : Module.IsTorsion R M := by
    intro x
    have hn : ¬Function.Injective (fun r : R => r • x) :=
      fun hi => Infinite.not_finite (Finite.of_injective _ hi)
    obtain ⟨a,b,h,hne⟩ := Function.not_injective_iff.mp hn
    refine ⟨⟨a-b,mem_nonZeroDivisors_iff_ne_zero.mpr (sub_ne_zero.mpr hne)⟩,?_⟩
    change (a-b) • x = 0
    rw [sub_smul, h, sub_self]
  let _ : Module.Finite R M := Module.Finite.of_finite
  obtain ⟨ι,fi,p,_,n,⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion htor
  let I (i : ι) := Submodule.span R ({p i ^ n i} : Set R)
  let Y (i : ι) := R ⧸ I i
  let l : M ≃ₗ[R] (∀ i, Y i) := e.trans (DirectSum.linearEquivFunOnFintype R ι Y)
  let g (i : ι) := l.symm.toLinearMap.comp (LinearMap.single R Y i)
  let f (i : ι) := (g i).comp ((LinearMap.proj i).comp l.toLinearMap)
  refine ⟨ι,fi,f,fun i => ?_,fun x => ?_⟩
  · refine ⟨g i ((I i).mkQ 1),fun x => ?_⟩
    obtain ⟨r,hr⟩ := (I i).mkQ_surjective (l x i)
    refine ⟨r,?_⟩
    change g i (l x i) = _
    rw [← hr, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
  · apply l.injective
    rw [map_sum]
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · change l (l.symm (LinearMap.single R Y i (l x i))) i = _
      rw [l.apply_symm_apply,LinearMap.single_apply,Pi.single_eq_same]
    · intro j _ hji
      change l (l.symm (LinearMap.single R Y j (l x j))) i = _
      rw [l.apply_symm_apply,LinearMap.single_apply,Pi.single_eq_of_ne (Ne.symm hji)]
    · simp

end FourClasses
end
