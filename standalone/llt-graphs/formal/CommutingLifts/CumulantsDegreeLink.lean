module
public import CommutingLifts.CumulantsCovectorDegree

/-!
# The accumulated internal degree in successive dual connecting maps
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

abbrev weights (n : ℕ) (x : F.diagram.slot n) := w (x.1.val.headD ⊤) x.2

include h in
theorem boundary_pure {x : F.diagram.Vec n} (hx : Degree.Pure (F.weights w n) d x) :
    Degree.Pure (F.weights w (n+1)) d (F.diagram.boundary n x) := by
  have he : F.applyAt F (part w d) x = x := funext hx
  have hz := F.chain_map F (F.truncation w d h) x
  rw [he] at hz
  exact fun i => congrFun hz.symm i

omit [IsDomain K] in
theorem shift_multiple (f : Pol K s) {r : Pol K s} (hr : r.IsHomogeneous (N+1))
    (k : ℕ) :
    slice p (d+(q+(k+1)*(N+1))) (r*f) = r * slice p (d+(q+k*(N+1))) f := by
  rw [times hr,Nat.succ_mul,add_comm p (N+1),
    show d+(q+(k*(N+1)+(N+1))) = (N+1)+(d+(q+k*(N+1))) by omega,offset]

def dualPiece {N : ℕ} (k : ℕ) (a : Covector (Pol K s) F.diagram.Vec k) :
    Covector (Pol K s) F.diagram.Vec k :=
  sectionForm (F.weights w (k+1)) p (q+k*(N+1)) a

include h in
theorem degree_link (hk : k < s) {a : Covector (Pol K s) F.diagram.Vec k}
    {b : Covector (Pol K s) F.diagram.Vec (k+1)}
    (hl : (powers N K s).Link F.diagram.complex k k a b) :
    (powers N K s).Link F.diagram.complex k k
      (F.dualPiece w p q (N := N) k a) (F.dualPiece w p q (N := N) (k+1) b) := by
  let r := (powers N K s).x k
  have hr : r.IsHomogeneous (N+1) := by
    simpa only [r,powers,coords,dite_eq_left hk,one_mul] using
      (isHomogeneous_X K (⟨k,hk⟩ : Fin s)).pow (N+1)
  let f := (F.dualPiece w p q (N := N) (k+1) b).comp (F.diagram.boundary (k+1)) -
    r • (F.dualPiece w p q (N := N) k a)
  intro x
  change f x ∈ zone N K s k
  rw [← expansion x,map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  apply Submodule.smul_mem
  let t := F.weights w (k+1) j
  let _ : DecidableEq (F.diagram.slot (k+1)) := Classical.typeDecidableEq _
  let v := (Pi.single j 1 : F.diagram.Vec (k+1))
  have hv : Degree.Pure (F.weights w (k+1)) t v := pure_single (s := s) (K := K) (F.weights w (k+1)) j
  have hd := F.boundary_pure w t h hv
  have he := section_ideal N k (r := b (F.diagram.boundary _ v) - r * a v)
    (hl v) p (t+(q+(k+1)*(N+1)))
  rw [map_sub,shift_multiple p q t _ hr k] at he
  change f v ∈ _
  rw [show f v = sectionForm (F.weights w (k+2)) p (q+(k+1)*(N+1)) b
      (F.diagram.boundary (k+1) v) - r * sectionForm (F.weights w (k+1)) p
        (q+k*(N+1)) a v from rfl,on_pure _ _ _ hd,on_pure _ _ _ hv]
  exact he

include h in
theorem degree_path (hk : k ≤ s) {a : Covector (Pol K s) F.diagram.Vec 0}
    {b : Covector (Pol K s) F.diagram.Vec k}
    (hl : (powers N K s).Path F.diagram.complex a k b) :
    (powers N K s).Path F.diagram.complex (F.dualPiece w p q (N := N) 0 a) k
      (F.dualPiece w p q (N := N) k b) := by
  induction k with
  | zero => rw [Parameters.Path] at *; rw [hl]
  | succ k ih =>
    rw [Parameters.Path] at *
    obtain ⟨c,hc,he⟩ := hl
    exact ⟨_,ih (by omega) hc,F.degree_link w p q h hk he⟩

end Restrictions.System

end Cumulants

end
end CommutingLifts
