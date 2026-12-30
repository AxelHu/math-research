module
public import CommutingLifts.UnitCutsReadout
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Recovery from exact tests on a list of any length
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace UnitCuts

open Finset
open scoped Classical

namespace Readout

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Type*} [CommRing S]

open Matrix
/-- Multiplication by each test matrix is followed by removal of the
right pad. This definition also allows a rectangular initial row. -/
def propagate {σ : Type*} (B : Matrix ι ι S) (U : Matrix σ ι S) :
    List (Matrix ι ι S) → Matrix σ ι S
  | [] => U
  | P :: ps => propagate B (U * P * B) ps

theorem recover {σ : Type*} {M B : Matrix ι ι S} (h : M * B = 1)
    (U : Matrix σ ι S) (ps : List (Matrix ι ι S)) :
    propagate B ((U*M)*B) (ps.map fun T => T*M) = U * ps.prod := by
  induction ps generalizing U with
  | nil => simp [propagate, Matrix.mul_assoc, h]
  | cons p ps ih =>
    rw [List.map_cons, propagate, List.prod_cons]
    rw [Matrix.mul_assoc U M B, h, Matrix.mul_one, ← Matrix.mul_assoc U p M,
      ih, Matrix.mul_assoc]

theorem sandwich {σ τ : Type*} {M B : Matrix ι ι S} (h : M * B = 1)
    (U : Matrix σ ι S) (ps : List (Matrix ι ι S)) (V : Matrix ι τ S) :
    propagate B ((U*M)*B) (ps.map fun T => T*M) * V = U * ps.prod * V := by
  rw [recover h]

end Readout

end UnitCuts

end
end CommutingLifts
