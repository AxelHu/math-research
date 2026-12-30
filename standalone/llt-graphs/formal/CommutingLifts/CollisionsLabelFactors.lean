module
public import CommutingLifts.CollisionsLabelAssemble

/-!
# One-site sections and inverses of the assembled motion
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

universe u


namespace Labelled
open Split Regular Motion Bridge

variable {I : Type u} [LinearOrder I] [Fintype I] (A B D : Labelled I)
    {s n t m : ℕ} {K L : Type*} [Field K] [LinearOrder L] [Fintype L]

attribute [local instance high] regionEq


variable {A B D}

omit [LinearOrder I] [Fintype L] in
theorem tensor_single (A : Labelled I) (x : Word A.V L) :
    (Pi.single x 1 : Word A.V L → K) =
      tensor A (fun i => Pi.single (cut A.grid (A.slot i) x) 1) := by
  rw [Motion.delta_tensor A.grid]
  funext y
  exact (Equiv.prod_comp A.name
    (fun i => (Pi.single (cut A.grid (site i) x) 1 : Word (Box A.grid i) L → K)
      (cut A.grid (site i) y))).symm

theorem position (M : Family A B K) (y : Word B.V L) (x : Word A.V L) :
    (assemble M).onWords L y x =
      ∏ i, (M i).onWords L (cut B.grid (B.slot i) y) (cut A.grid (A.slot i) x) := by
  have hcol := congrFun (pure M
    (fun i => Pi.single (cut A.grid (A.slot i) x) 1)) y
  rw [← tensor_single,tensor,mulVec_single_one] at hcol
  simp only [Matrix.mulVec_single_one] at hcol
  exact hcol

theorem inverse (M : Family A B K) (N : Family B A K)
    (h : ∀ (i : I) (x : Word (A.Bin i) L → K),
      (N i).onWords L *ᵥ ((M i).onWords L *ᵥ x) = x) :
    ∀ x : Word A.V L → K, (assemble N).onWords L *ᵥ ((assemble M).onWords L *ᵥ x) = x := by
  have he : (assemble N).onWords L * (assemble M).onWords L = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro x
    rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec,tensor_single A,pure,pure]
    simp_rw [h]
  intro x
  rw [Matrix.mulVec_mulVec,he,Matrix.one_mulVec]

abbrev Rest (A : Labelled I) (i : I) := A.grid.Region (Outside (A.slot i))

def remainder (M : Family A B K) (i : I) (y : Word (B.Rest i) L)
    (x : Word (A.Rest i) L) : K :=
  ∏ j ∈ univ.erase i, if t : j ≠ i then
    (M j).onWords L (offsite B.grid (B.name.injective.ne t) y)
      (offsite A.grid (A.name.injective.ne t) x) else 1

theorem split_cell (M : Family A B K) (i : I) (y : Word (B.Rest i) L)
    (x : Word (A.Rest i) L) (b : Word (B.Bin i) L) (a : Word (A.Bin i) L) :
    (assemble M).onWords L (paste B.grid (B.slot i) b y) (paste A.grid (A.slot i) a x) =
      remainder M i y x * (M i).onWords L b a := by
  rw [position,← prod_erase_mul _ _ (mem_univ i),cut_paste,cut_paste]
  congr 1
  apply prod_congr rfl
  intro j hj
  have he := (mem_erase.mp hj).1
  rw [dite_eq_left he]
  exact congrArg₂ ((M j).onWords L) (cut_offsite B.grid (B.name.injective.ne he) y b)
    (cut_offsite A.grid (A.name.injective.ne he) x a)

theorem sections (M : Family A B K) (i : I) (y : Word (B.Rest i) L)
    (v : Word A.V L → K) :
    sectionAt B.grid (B.slot i) y ((assemble M).onWords L *ᵥ v) =
      ∑ x, remainder M i y x • ((M i).onWords L *ᵥ sectionAt A.grid (A.slot i) x v) := by
  funext b
  change (∑ a, (assemble M).onWords L (paste B.grid (B.slot i) b y) a * v a) = _
  rw [← Equiv.sum_comp (decompose A.grid (A.slot i) L).symm,Fintype.sum_prod_type,Finset.sum_apply]
  apply sum_congr rfl
  intro x _
  rw [Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  change (assemble M).onWords L _ (paste A.grid (A.slot i) a x) * v _ = _
  rw [split_cell,mul_assoc]
  rfl

end Labelled

end Collisions

end
end CommutingLifts
