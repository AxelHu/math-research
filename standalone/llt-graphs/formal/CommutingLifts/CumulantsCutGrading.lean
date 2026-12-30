module
public import CommutingLifts.CumulantsJoinDegrees

/-!
# The shift of the presentation and all homogeneous scalar functionals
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

theorem dual_root (N : ℕ) (a : Forms K s I) :
    F.dualPiece w p q (N := N) 0 (a.comp (F.readAt (root s))) =
      (sectionForm (w ⊤) p q a).comp (F.readAt (root s)) := by
  apply LinearMap.ext
  intro x
  rw [← expansion x,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul]
  apply congrArg
  let v : F.diagram.Vec 1 := @Pi.single (F.diagram.slot 1) (fun _ => Pol K s) _
    (Classical.typeDecidableEq _) i 1
  have hv : Degree.Pure (F.weights w 1) (F.weights w 1 i) v :=
    pure_single (K := K) (s := s) (F.weights w 1) i
  have he : Degree.Pure (w ⊤) (F.weights w 1 i) (F.readAt (root s) v) :=
    fun j => hv ⟨root s,j⟩
  simp only [dualPiece,zero_mul,add_zero,LinearMap.comp_apply]
  exact (on_pure _ _ _ hv).trans (on_pure _ _ _ he).symm

omit [IsDomain K] in
theorem trace_degree (N : ℕ) (r : Pol K s) :
    (slice p (d+(q+s*(N+1))) r).coeff (corner N s) =
      if d+q+s = p then r.coeff (corner N s) else 0 := by
  have ht : (corner N s).degree = s*N := by
    rw [Finsupp.degree_eq_sum]
    simp [corner_at]
  rw [slice,Nat.mul_succ s N]
  split
  · rw [coeff_homogeneousComponent,ht]
    exact if_congr (by omega) rfl rfl
  · rw [ite_eq_right (show d+q+s ≠ p by omega)]
    rfl

/-- Duality is homogeneous with the convention M(s)_j = M_{j+s}.
A form of degree q-p pairs only with cokernel degree p-q-s. -/
theorem pairCuts_degree (a : Forms K s I) (x : F.Top w d) :
    F.pairCuts (sectionForm (w ⊤) p q a) (F.intoTotal w d h x) =
      if d+q+s = p then F.pairCuts a (F.intoTotal w d h x) else 0 := by
  obtain ⟨b,hb⟩ := F.polynomial_resolution.path_from (a.comp (F.readAt (root s))) le_rfl
  have he := F.degree_path w p q h le_rfl hb
  rw [F.dual_root] at he
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [F.intoTotal_mk]
  let v := F.push w d (s+1) x
  have e₁ : F.pairCuts a (F.diagram.complex.cls s v) = (b v).coeff (corner F.bound s) :=
    F.polynomial_resolution.read_pair hb v
  have e₂ : F.pairCuts (sectionForm (w ⊤) p q a) (F.diagram.complex.cls s v) =
      ((F.dualPiece w p q (N := F.bound) s b) v).coeff (corner F.bound s) :=
    F.polynomial_resolution.read_pair he v
  rw [e₂,e₁,dualPiece,on_pure _ _ _ (F.pure_push w d (s+1) x),trace_degree]

theorem dual_representative (f : Module.Dual K (F.Top w d)) :
    ∃ a : Forms K s I, sectionForm (w ⊤) (d+s) 0 a = a ∧
      ∀ x, F.pairCuts a (F.intoTotal w d h x) = f x := by
  obtain ⟨a,ha⟩ := F.pairCuts_onto (f.comp (F.fromTotal w d h))
  refine ⟨_,section_twice _ _ _ a,fun x => ?_⟩
  rw [F.pairCuts_degree,add_zero,ite_eq_left rfl,ha,LinearMap.comp_apply,F.retract]

end Restrictions.System

end Cumulants

end
end CommutingLifts
