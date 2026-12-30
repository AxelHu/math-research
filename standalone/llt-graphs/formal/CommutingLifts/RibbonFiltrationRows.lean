module

public import CommutingLifts.RibbonFiltrationGraded
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Jet coefficients for row repetitions

Each box is a slot in a multilinear expression. The map to row indices
identifies the vectors in each row before evaluating the expression.
For a diagram one may take the pure tensor followed by column alternation.
The argument also works with any multilinear expression on the slots.
-/

@[expose] public section

namespace CommutingLifts.RibbonFiltration
noncomputable section

open Polynomial Finset
open scoped Classical

open TensorProduct
open scoped TensorProduct

variable {K W V : Type*} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V]

variable {I A : Type*} [Fintype I] (row : I → A) (P : MultilinearMap (RingHom.id K) (fun _ : I => W) V)

/-- Insert the same vector at all slots of the same row. -/
def repeated (x : A → W) := P (x ∘ row)

/-- Replace exactly j slots by vectors of the specified direction. -/
def term (x z : A → W) (j : ℕ) :=
  ∑ s : Finset I with s.card = j, P (s.piecewise (z ∘ row) (x ∘ row))

omit [Fintype I] in
private theorem separate (x z : A → W) (s : Finset I) (a : K) :
    P (s.piecewise (fun i => a • z (row i)) (x ∘ row)) =
      a^s.card • P (s.piecewise (z ∘ row) (x ∘ row)) := by
  let m := s.piecewise (z ∘ row) (x ∘ row)
  have he : s.piecewise (fun i => a • z (row i)) (x ∘ row) =
      s.piecewise (fun i => a • m i) m := by
    ext i
    by_cases h : i ∈ s <;> simp [piecewise, h, m]
  rw [he]
  simpa only [RingHom.id_apply,prod_const] using P.map_piecewise_smul (fun _ => a) m s

theorem row_expansion :
    Expansion K (repeated row P) (term row P) (Fintype.card I) := by
  intro x z a
  have he : (x + a • z) ∘ row = (fun i => a • z (row i)) + (x ∘ row) := by
    ext i
    exact add_comm _ _
  have hc : ∀ s ∈ (univ : Finset (Finset I)), s.card ∈ range (Fintype.card I+1) :=
    fun s _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ s))
  rw [repeated,he,P.map_add_univ,← sum_fiberwise_of_maps_to (g := Finset.card) hc]
  refine sum_congr rfl fun j _ => ?_
  rw [term,Finset.smul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [separate,(mem_filter.mp hs).2]

variable [Infinite K]

theorem row_stable (k : ℕ) :
    ∀ w ∈ jets K (repeated row P) (term row P) (Fintype.card I) k,
      TensorProduct.comm K V V w ∈ jets K (repeated row P) (term row P) (Fintype.card I) k :=
  swap_stable (row_expansion row P) k

theorem row_sign (k : ℕ) :
    swapGrade (row_expansion row P) k = (-1 : K)^k • 1 :=
  graded_sign (row_expansion row P) k

end
end CommutingLifts.RibbonFiltration
