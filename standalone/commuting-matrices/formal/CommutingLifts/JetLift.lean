module
public import CommutingLifts.IntegralTrace
public import CommutingLifts.Extension

/-!
# Lifting a first jet over a local coefficient ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Jets

open Matrix

variable {I R S : Type*} [CommRing R] [CommRing S] [Fintype I]

lemma map_comm (f : R →+* S) (X Y : Matrix I I R) :
    commutator (X.map f) (Y.map f) = (commutator X Y).map f := by
  classical
  change commutator (f.mapMatrix X) (f.mapMatrix Y) = f.mapMatrix (commutator X Y)
  rw [commutator,commutator,map_sub,map_mul,map_mul]

lemma map_quad (f : R →+* S) (T V : Triple I R) :
    quad (project f T) (project f V) = f (quad T V) := by
  simp only [quad,project,pair,equations,map_comm,← Matrix.map_mul,map_add,
    Matrix.trace,diag_apply,map_sum,Matrix.map_apply]

/-- First jets over a general coefficient ring. -/
def Jet (T V : Triple I R) : Prop := IsCommuting T ∧ deriv T V = 0

def JetLift (f : R →+* S) (T V : Triple I S) : Prop :=
  ∃ A X : Triple I R, project f A = T ∧ project f X = V ∧ Jet A X

/-- If elements nonzero in the residue are units, a nonzero quadratic trace
rules out every lifting of the jet as soon as two is nonzero. -/
theorem no_jet (f : R →+* S) (hf : ∀ a, f a ≠ 0 → IsUnit a) (ht : (2 : R) ≠ 0)
    {T V : Triple I S} (hv : quad T V ≠ 0) :
    ¬ JetLift f T V := by
  rintro ⟨A,X,rfl,rfl,_,hx⟩
  rw [map_quad] at hv
  have hh := hf _ hv
  apply ht
  apply hh.mul_right_cancel
  rw [quad_torsion hx,zero_mul]

end Jets

end
end CommutingLifts
