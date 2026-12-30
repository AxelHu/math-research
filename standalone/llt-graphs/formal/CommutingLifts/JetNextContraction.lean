module
public import CommutingLifts.JetNextBlocks
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# A tricolour mixed derivative factors through the product of upper triangular matrices
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetNext

open Finset
open scoped Classical

namespace Blocks
variable {I V K : Type*} [LinearOrder I] [Fintype I] [AddCommGroup V] [CommRing K] [Module K V]

def Upper (T : Matrix I I K) := ∀ i j, ¬ i ≤ j → T i j = 0

variable (K) in
def expansion (op : I → I → AddMonoid.End V) (T : Matrix I I K) (v : V) :=
  ∑ i, ∑ j, T i j • op i j v

namespace Action
variable (op : Action I V)

def phi (g : V) (Z : Matrix I I K) : V :=
  ∑ i, ∑ l, Z i l • coefficient op g i l

lemma phi_sub (g : V) (Y Z : Matrix I I K) :
    op.phi g (Y - Z) = op.phi g Y - op.phi g Z := by
  simp [phi, sub_smul, sum_sub_distrib]

variable {op} {g : V} {T S : Matrix I I K}

theorem factor (h : op.Input g) (ht : Upper T) (hs : Upper S)
    (lin : ∀ k l (z : K) (v : V), op.B k l (z • v) = z • op.B k l v) :
    expansion K op.B S (expansion K op.A T g) = op.phi g (T * S) := by
  have part (i j k l : I) :
      S k l • (T i j • op.B k l (op.A i j g)) =
      if j = k then (T i j * S k l) • op.coefficient g i l else 0 := by
    by_cases u : i ≤ j
    · by_cases v : k ≤ l
      · rw [contraction h _ _ _ _ u v]
        split
        · rw [← mul_smul, mul_comm]
        · simp
      · simp [hs _ _ v]
    · simp [ht _ _ u]
  unfold expansion phi
  simp only [map_sum, lin, smul_sum, part, Matrix.mul_apply, sum_smul]
  have rotate (f : I → I → I → I → V) :
      (∑ k, ∑ l, ∑ i, ∑ j, f k l i j) = ∑ i, ∑ l, ∑ k, ∑ j, f k l i j := by
    rw [sum_comm]
    conv_lhs =>
      enter [2,l]
      rw [sum_comm]
    rw [sum_comm]
  rw [rotate]
  simp

end Action
end Blocks

end JetNext

end
end CommutingLifts
