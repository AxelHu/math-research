module
public import CommutingLifts.MatroidTestsMask
public import CommutingLifts.MatroidTestsPlaced

/-!
# The Schur coefficients of a truncated alternating sum of actual LLT transforms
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

theorem zero_expand (m r : ℕ) :
    Cumulative.Expanded r (0 : MvPolynomial (Fin m) ℤ[X]) := by
  unfold Cumulative.Expanded
  simp [schurCoeff]

theorem window_expand {m r : ℕ} (f : Vertex n → MvPolynomial (Fin m) ℤ[X])
    (he : ∀ u, Cumulative.Expanded r (f u)) (p b : ℕ) :
    Cumulative.Expanded r (Band.window f p b) := by
  induction b generalizing p with
  | zero => exact zero_expand _ _
  | succ b ih =>
    rw [Band.window]
    refine Cumulative.Expanded.sub ?_ (ih _)
    suffices ∀ S : Finset (Vertex n), Cumulative.Expanded r (∑ u ∈ S, f u) from this _
    intro S
    induction S using Finset.induction_on with
    | empty => rw [sum_empty]; exact zero_expand _ _
    | @insert u S h ht =>
      rw [sum_insert h,← sub_neg_eq_add,← zero_sub (∑ x ∈ S, f x)]
      exact (he u).sub ((zero_expand _ _).sub ht)

def upper (A : Vertex n → Labelled I) (c : I → Clr s) (B : Graphic s d) (m p : ℕ) :=
  Band.tail p (fun u => B.psi ((A u).setting c) m)

omit [LinearOrder I] in
theorem upper_zero (m : ℕ) : upper A c B m 0 = mixed A c B m := Band.tail_zero _

variable [CharZero K] {M} (Z : M.Labels U) [Fintype U] {m : ℕ}

include Z

omit [CharZero K] in
theorem upper_expand (m p : ℕ) :
    Cumulative.Expanded (Fintype.card U) (upper A c B m p) := by
  refine window_expand _ (fun u => ?_) _ _
  rw [Fintype.card_congr (Z.e u), B.psi_eq]
  have he := (B.positivity ((A u).setting c) m).2.1
  rw [B.psi_eq] at he
  exact Cumulative.expanded_enumeration _ he

theorem upper_coeff (a : Fin m → ℕ) (p k : ℕ) :
    (schurCoeff a (upper A c B m p)).coeff k =
      Band.tail p (fun u => Types.score ((representation c S B Z k).atV u) a) := by
  change reader a k (Band.tail _ _) = _
  rw [Band.tail_map]
  apply congrArg (Band.tail p)
  funext u
  change (schurCoeff a (B.psi ((A u).setting c) m)).coeff k =
    Types.score (Types.change (Z.e u) (B.family.rep S ((A u).setting c) k)) a
  rw [B.psi_eq, B.family.schur_formula _ S, Types.change_score]
  rfl

theorem upper_cycles (hi : T.Lower B h) (hl : Local M c T) (p : ℕ) (hp : n-h ≤ p)
    (a : Fin m → ℕ) (ha : Antitone a) (k : ℕ) :
    (schurCoeff a (upper A c B m p)).coeff k =
      Types.score (Band.close (representation c S B Z k) p) a := by
  rw [upper_coeff c S B Z]
  exact Band.cycle_score _ (quotient_commutes M c S B k) ha p
    (fun j hj => amplitude M c S B k hi hl j (by omega))

theorem upper_bound (hi : T.Lower B h) (hl : Local M c T) (p : ℕ) (hp : n-h ≤ p+1)
    (a : Fin m → ℕ) (ha : Antitone a) (k : ℕ) :
    (schurCoeff a (upper A c B m p)).coeff k ≤
      Types.score (Band.close (representation c S B Z k) p) a := by
  rw [upper_coeff c S B Z]
  exact Band.cycle_bound _ (quotient_commutes M c S B k) ha p
    (fun j hj => amplitude M c S B k hi hl j (by omega))

end Changes

end MatroidTests

end
end CommutingLifts
