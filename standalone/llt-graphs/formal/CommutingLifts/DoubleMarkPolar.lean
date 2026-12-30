module
public import CommutingLifts.DoubleMarkAnnihilator
public import Mathlib.Algebra.Module.BigOperators

/-!
# Transport of the first polarized relations over an arbitrary module
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace DoubleMark

open Finset
open scoped Classical

namespace Polar
open PowerBridge.Corner

variable {R I M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The signed two-slot contractions in the double-mark complex. -/
def Relations (N : Matrix I I R) (W : I → I → M) : Prop :=
  ∀ i j k l, N i j • W k l + N k l • W i j = N i l • W k j + N k j • W i l

variable [Fintype I] {N T : Matrix I I R} {W : I → I → M}

theorem sum_first (h : Relations N W) (a : I → R) (j k l : I) :
    row N a j • W k l + N k l • ∑ i, a i • W i j =
    row N a l • W k j + N k j • ∑ i, a i • W i l := by
  unfold row
  simp only [sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [smul_add, smul_smul, mul_comm] using congrArg (a i • ·) (h i j k l)

theorem sum_second (h : Relations N W) (b : I → R) (i k l : I) :
    col N b i • W k l + N k l • ∑ j, b j • W i j =
    N i l • ∑ j, b j • W k j + col N b k • W i l := by
  unfold col
  simp only [sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa only [smul_add, smul_smul, mul_comm] using congrArg (b j • ·) (h i j k l)

theorem exchange (h : Relations N W)
    (hL : ∀ i j, ∑ t, T i t • W t j = 0) (hR : ∀ i j, ∑ t, T t j • W i t = 0)
    (i j k l : I) :
    (T*N) i j • W k l = (T*N) i l • W k j ∧
    (N*T) i j • W k l = (N*T) k j • W i l := by
  constructor
  · simpa only [row, Matrix.mul_apply, hL, smul_zero, add_zero] using
      sum_first h (T i) j k l
  · simpa only [col, Matrix.mul_apply, hR, smul_zero, add_zero, zero_add] using
      sum_second h (fun t => T t j) i k l

theorem pair (h : Relations N W) (a b : I → R)
    (ha : ∀ j, ∑ i, a i • W i j = 0) (hb : ∀ i, ∑ j, b j • W i j = 0)
    (k l : I) : phi N a b • W k l = 0 := by
  have hs (j : I) : row N a j • W k l = row N a l • W k j := by
    simpa only [ha, smul_zero, add_zero] using sum_first h a j k l
  unfold phi
  rw [sum_smul]
  calc
    _ = ∑ j, row N a l • b j • W k j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, mul_smul, hs, smul_comm]
    _ = 0 := by rw [← Finset.smul_sum, hb, smul_zero]

end Polar

end DoubleMark

end
end CommutingLifts
