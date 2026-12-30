module
public import CommutingLifts.CumulantsCutLayer

/-!
# Splitting off all degrees and finite integral freeness on both sides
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

open Degree MvPolynomial
variable (w : Part s → I → ℕ) (p q d : ℕ) (h : F.Graded w)

theorem orthogonal_degrees (j : ℕ) (hj : d ≠ j) (x : F.Top w j) :
    F.fromTotal w d h (F.intoTotal w j h x) = 0 := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [F.intoTotal_mk,F.fromTotal_mk]
  have he : F.pull w d (s+1) (F.push w j (s+1) x) = 0 := by
    funext e
    rcases e with ⟨l,i,m⟩
    change (build _ j (fun t => x ⟨l,i,t⟩)).coeff m.val = 0
    have hm := m.property
    rw [coeff_build,dite_eq_right (fun hz => hj (hm.symm.trans hz))]
  rw [he]
  rfl

def decompose (N : ℕ) (h : F.Graded w) : F.Total →ₗ[K] (∀ j : Fin (N+1), F.Top w j) :=
  LinearMap.pi fun j => F.fromTotal w j h

def reassemble (N : ℕ) (h : F.Graded w) : (∀ j : Fin (N+1), F.Top w j) →ₗ[K] F.Total :=
  ∑ j : Fin (N+1), (F.intoTotal w j h).comp (LinearMap.proj j)

theorem project_one (v : ∀ j : Fin (N+1), F.Top w j) :
    F.decompose w N h (F.reassemble w N h v) = v := by
  funext j
  rw [decompose,LinearMap.pi_apply,reassemble,LinearMap.sum_apply,map_sum,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · exact F.retract w j h _
  · intro k _ hk
    exact F.orthogonal_degrees w j h k (fun he => hk (Fin.ext he.symm)) _

theorem project_all (hb : ∀ j, N < j → Subsingleton (F.Top w j)) (x : F.Total) :
    F.reassemble w N h (F.decompose w N h x) = x := by
  refine F.total_induction w h (M := fun v => F.reassemble w N h (F.decompose w N h v) = v)
    (by simp) (fun _ _ hx hy => by rw [map_add,map_add,hx,hy]) ?_ x
  intro j v
  by_cases hj : j ≤ N
  · let i : Fin (N+1) := ⟨j,by omega⟩
    rw [reassemble,LinearMap.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · exact congrArg (F.intoTotal w j h) (F.retract w j h v)
    · intro k _ hk
      rw [LinearMap.comp_apply,LinearMap.proj_apply,decompose,LinearMap.pi_apply,
        F.orthogonal_degrees w _ h _ (fun e => hk (Fin.ext e)),map_zero]
  · have := hb j (lt_of_not_ge hj)
    rw [Subsingleton.elim v 0]
    simp

def totalEquiv (h : F.Graded w) (hb : ∀ j, N < j → Subsingleton (F.Top w j)) :
    F.Total ≃ₗ[K] (∀ j : Fin (N+1), F.Top w j) :=
  LinearEquiv.ofLinearMap (F.decompose w N h) (F.reassemble w N h)
    (LinearMap.ext (F.project_one w h)) (LinearMap.ext (F.project_all w h hb))

include h in
theorem finite_free_total [IsPrincipalIdealRing K] :
    Module.Finite K F.Total ∧ Module.Free K F.Total := by
  obtain ⟨N,hb⟩ := F.finite_support w h
  let e := F.totalEquiv w h hb
  let _ : ∀ j : Fin (N+1), Module.Finite K (F.Top w j) := fun j => (F.lattice w j h).1
  let _ : ∀ j : Fin (N+1), Module.Free K (F.Top w j) := fun j => (F.lattice w j h).2
  exact ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,
    Module.Free.of_equiv e.symm⟩

include h in
theorem finite_free_dual [IsPrincipalIdealRing K] :
    Module.Finite K F.Presented ∧ Module.Free K F.Presented := by
  obtain ⟨hf,hg⟩ := F.finite_free_total w h
  let e := F.presentation
  exact ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,
    Module.Free.of_equiv e.symm⟩

end Restrictions.System

end Cumulants

end
end CommutingLifts
