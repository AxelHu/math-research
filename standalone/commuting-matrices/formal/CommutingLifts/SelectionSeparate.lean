module
public import CommutingLifts.SelectionLayer

/-!
# Separation by the smallest exponent of the extra point
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Finset MvPolynomial

variable {n l d e : ℕ}

variable {R : Type*} [CommRing R]

open Fin.Embedding

/-- Read out a block at zero-exponent available letters. -/
theorem own_layer (B : System n l R) (b : Layer n l d) (r : b.Mode e) (i : Fin n)
    (hi : i ∈ zerosAt b.x b.w) :
    candidateTable B ⟨b,r⟩ (raiseAt b.x i b.shift) (snoc b.w (mem_free.mp (mem_filter.mp hi).1)) =
      B b.x b.w b.x b.w * X i ^ r.1.val * monomial r.2.val 1 := by
  simp only [candidateTable, extendTable, snoc_last, init_snoc, raise_here, Nat.le_add_left,
    ite_true, lower_raise]

/-- Layers with a smaller or tied priority give zero at these readouts. -/
theorem other_layer {B : System n l R} (hb : Triangular B) (b a : Layer n l d)
    (h : a.key ≤ b.key) (hne : a ≠ b) (r : a.Mode e) (i : Fin n)
    (hi : i ∈ zerosAt b.x b.w) :
    candidateTable B ⟨a,r⟩ (raiseAt b.x i b.shift) (snoc b.w (mem_free.mp (mem_filter.mp hi).1))
      = 0 := by
  have hz := (mem_filter.mp hi).2
  simp only [candidateTable, extendTable, snoc_last, init_snoc, raise_here, hz, zero_add]
  have he : a.1.val < b.1.val ∨ a.1.val = b.1.val ∧ level a.x a.w ≤ level b.x b.w :=
    Prod.Lex.toLex_le_toLex.mp h
  rcases he with ht | ⟨ht,hl⟩
  · have hu : ¬a.shift ≤ b.shift := by
      have := b.bounded
      unfold Layer.shift
      omega
    rw [ite_eq_right hu]
  · have hs : a.shift = b.shift := by rw [Layer.shift, Layer.shift, ht]
    have hv : B a.x a.w b.x b.w = 0 := by
      by_contra hu
      obtain ⟨hx,hw⟩ := (hb a.x a.w).earlier b.x b.w hl hu
      exact hne (Layer.ext_coords hx.symm hw.symm)
    rw [hs, ite_eq_left le_rfl, lower_raise, hv, zero_mul, zero_mul]

end Plane

end
end CommutingLifts
