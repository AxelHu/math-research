module
public import CommutingLifts.MatroidTestsHit
public import CommutingLifts.MatroidTestsLift
public import CommutingLifts.MatroidTestsPlaced
public import CommutingLifts.CollisionsForestTree

/-!
# Identical responses for spanning tests that agree on the hit partitions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

universe u

open Equiv Matrix Coordinate Stock Restrictions Cube Cube.Vertex
open Collisions Collisions.Regular Collisions.Labelled Collisions.Motion
open Collisions.Motion.Arrow Collisions.Staircase Collisions.Forest
attribute [local instance high] Collisions.Split.regionEq

namespace Changes

variable {s d n h : ℕ} {I U : Type u} [LinearOrder I] {K : Type*} [Field K]
    {A : Vertex n → Labelled I} (M : Board A K) (c : I → Clr s)
    (S : Slice K s d) (B C : Graphic s d) {T : Groups s n}

open Alternant Polynomial

open Regular

variable {e : ℕ} (Q : Graphic s e)

theorem delta_mobius {R : Type*} [AddCommGroup R] (f : Vertex n → Part s → R) :
    difference (fun u => B.family.mobius (f u)) =
      B.family.mobius (fun π => difference (fun u => f u π)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [difference]
    have he (x : Vertex n) : B.family.mobius (f (bit false x)) -
        B.family.mobius (f (bit true x)) =
        B.family.mobius (fun π => f (bit false x) π - f (bit true x) π) := by
      simp only [Flats.mobius,Finset.sum_sub_distrib,smul_sub]
    simp_rw [he]
    exact ih (fun x π => f (bit false x) π - f (bit true x) π)

def response (A : Vertex n → Labelled I) (c : I → Clr s) (m : ℕ) (π : Part s) :=
  difference (fun u => character ((A u).setting c) π m)

omit [LinearOrder I] in
theorem cleared (m : ℕ) :
    MvPolynomial.C ((X-1 : ℤ[X])^d) * mixed A c B m =
      B.family.mobius (response A c m) := by
  let g : MvPolynomial (Fin m) ℤ[X] →+ MvPolynomial (Fin m) ℤ[X] :=
    AddMonoidHom.mulLeft (MvPolynomial.C ((X-1 : ℤ[X])^d))
  change g (difference _) = _
  rw [← difference_map]
  unfold response
  rw [← delta_mobius B (fun u π => character ((A u).setting c) π m)]
  refine congrArg difference (funext fun u => ?_)
  change MvPolynomial.C _ * B.psi ((A u).setting c) m = _
  rw [← (B.positivity ((A u).setting c) m).1]
  simp only [Flats.raw,Regular.product]

variable [CharZero K] {M} (Z : M.Labels U) [Fintype U]

include Z

theorem vanish (hl : Local M c T) (m : ℕ) (π : Part s) (hp : ¬T.Hit π) :
    response A c m π = 0 := by
  obtain ⟨i,he⟩ := not_forall.mp hp
  apply cancel_direction _ i
  intro x y f
  obtain ⟨R,hR,ht,hs⟩ := hl f π (not_not.mp he)
  exact ((M.forward f).all c π).equal (Z.e x) (Z.e y) (Z.act f) ht hs hR m

theorem same_numerator (hl : Local M c T)
    (h : ∀ π, T.Hit π → (B.close π = ⊤ ↔ Q.close π = ⊤)) (m : ℕ) :
    MvPolynomial.C ((X-1 : ℤ[X])^d) * mixed A c B m =
      MvPolynomial.C ((X-1 : ℤ[X])^e) * mixed A c Q m := by
  rw [cleared,cleared]
  exact B.family.agree Q.family h _ (vanish c Z hl m)

end Changes

end MatroidTests

end
end CommutingLifts
