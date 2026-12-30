module
public import CommutingLifts.CumulantsDegreeLink

/-!
# Identifying the direct sum of actual cokernels with the polynomial cokernel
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

/-- The maps between the polynomial cokernel and its homogeneous pieces. -/
def intoTotal (h : F.Graded w) : F.Top w d →ₗ[K] F.Total :=
  Submodule.mapQ _ ((F.diagram.boundary s).range.restrictScalars K) (F.push w d (s+1)) (by
    rintro _ ⟨u,rfl⟩
    exact ⟨_,F.lifts w d h s u⟩)

def fromTotal (h : F.Graded w) : F.Total →ₗ[K] F.Top w d :=
  Submodule.mapQ ((F.diagram.boundary s).range.restrictScalars K) _ (F.pull w d (s+1)) (by
    rintro _ ⟨u,rfl⟩
    exact ⟨_,(F.descends w d h s u).symm⟩)

theorem intoTotal_mk (x : Term w d K (s+1)) :
    F.intoTotal w d h (Submodule.Quotient.mk x) = F.diagram.complex.cls s (F.push w d (s+1) x) :=
  rfl

theorem fromTotal_mk (x : F.diagram.Vec (s+1)) :
    F.fromTotal w d h (F.diagram.complex.cls s x) = Submodule.Quotient.mk (F.pull w d (s+1) x) :=
  rfl

theorem retract (x : F.Top w d) : F.fromTotal w d h (F.intoTotal w d h x) = x := by
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [F.intoTotal_mk,F.fromTotal_mk,F.recover]

theorem pure_push (n : ℕ) (x : Term w d K n) :
    Degree.Pure (F.weights w n) d (F.push w d n x) := by
  have he := F.pushed w d n (F.push w d n x)
  rw [F.recover] at he
  exact fun j => congrFun he.symm j

/-- The top degrees span the entire polynomial cokernel. -/
theorem total_induction {M : F.Total → Prop} (hz : M 0)
    (ha : ∀ x y, M x → M y → M (x+y))
    (hb : ∀ j x, M (F.intoTotal w j h x)) (x : F.Total) : M x := by
  obtain ⟨v,rfl⟩ := cls_surj _ x
  rw [← expansion v,map_sum]
  have sums (S : Finset (F.diagram.slot (s+1))) (f : F.diagram.slot (s+1) → F.Total) (hf : ∀ i, M (f i)) :
      M (∑ i ∈ S, f i) := by
    induction S using Finset.induction_on with
    | empty => rwa [Finset.sum_empty]
    | @insert a S hS ih =>
      rw [Finset.sum_insert hS]
      exact ha _ _ (hf a) ih
  apply sums
  intro i
  induction v i using MvPolynomial.induction_on' with
  | add a b ha' hb' => rw [add_smul,map_add]; exact ha _ _ ha' hb'
  | monomial m c =>
    let j := F.weights w (s+1) i + m.degree
    let _ : DecidableEq (F.diagram.slot (s+1)) := Classical.typeDecidableEq _
    let v' := (monomial m c) • (Pi.single i 1 : F.diagram.Vec (s+1))
    have hv : Degree.Pure (F.weights w (s+1)) j v' := by
      intro a
      by_cases he : a = i
      · subst a
        simp only [v',Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
        rw [project (isHomogeneous_monomial c (show m.degree = m.degree from rfl)),ite_eq_left rfl]
      · simp [v',he]
    have ht := hb j (Submodule.Quotient.mk (F.pull w j (s+1) v'))
    rw [F.intoTotal_mk,F.pushed,show F.applyAt F (part w j) v' = v' from funext hv] at ht
    exact ht

end Restrictions.System

end Cumulants

end
end CommutingLifts
