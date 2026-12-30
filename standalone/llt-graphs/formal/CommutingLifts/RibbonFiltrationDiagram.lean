module

public import CommutingLifts.RibbonFiltrationInvariants
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Interchange of two diagram jets

The slot set is the set of boxes, with two maps recording row and
column membership. The signed sum over the column group acts on the
full tensor power. Its image on the row-invariant tensors is the
space used below, by `diagram_image`.

`diagramJets k` uses orders strictly below k. In the notation of (1.1)
this means `diagramJets 0` is zero and `diagramJets (k+1)` is Jₖ.
These statements do not require the shape to be a ribbon. Identifying
these jets with the normalized pair filtration, and hence computing
the LLT character, is a separate argument.
-/

@[expose] public section

namespace CommutingLifts.RibbonFiltration
noncomputable section

open Polynomial Finset
open scoped Classical


open PiTensorProduct
open scoped TensorProduct

variable (K W : Type*) [Field K] [AddCommGroup W] [Module K W]
variable {I A B : Type*} [Fintype I]

/-- Unnormalized column alternation. The column group consists of
all permutations preserving the column map. -/
def columnAlt (col : I → B) : Module.End K (PiTensorProduct K (fun _ : I => W)) :=
  ∑ σ ∈ rowPerms col, (((Equiv.Perm.sign σ : ℤ) : K) •
    (reindex K (fun _ : I => W) σ).toLinearMap)

/-- The slot multilinear expression before any row repetitions. -/
def alternatingSlots (col : I → B) :=
  (columnAlt K W col).compMultilinearMap (tprod K)

variable (row : I → A) (col : I → B)

/-- The subspace spanned by row-repeated column-alternated tensors. -/
def diagramSpace := generated K (repeated row (alternatingSlots K W col))

theorem diagram_image [CharZero K] :
    diagramSpace K W row col = (rowInvariants row K W).map (columnAlt K W col) :=
  generated_image_charZero row (columnAlt K W col)

variable [Infinite K]

/-- The actual filtration in the tensor square, indexed by a strict cutoff. -/
def diagramJets (k : ℕ) : Submodule K
    ((diagramSpace K W row col) ⊗[K] (diagramSpace K W row col)) :=
  jets K (vector K (repeated row (alternatingSlots K W col)))
    (inside (row_expansion row (alternatingSlots K W col))) (Fintype.card I) k

theorem diagram_initial :
    diagramJets K W row col 0 = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨_,_,i,_,hi,_⟩
  exact (Nat.not_lt_zero i hi).elim

theorem diagram_exhaustive :
    diagramJets K W row col (Fintype.card I + 1) = ⊤ :=
  row_generated_exhaustive row (alternatingSlots K W col)

theorem diagram_stable (k : ℕ) :
    ∀ t ∈ diagramJets K W row col k,
      TensorProduct.comm K _ _ t ∈ diagramJets K W row col k :=
  swap_stable (inside_expansion (row_expansion row (alternatingSlots K W col))) k

/-- Tensor interchange on Jₖ modulo Jₖ₋₁ has scalar (-1)^k. -/
theorem diagram_sign (k : ℕ) :
    swapGrade (inside_expansion (row_expansion row (alternatingSlots K W col))) k =
      (-1 : K)^k • 1 :=
  row_generated_sign row (alternatingSlots K W col) k

end
end CommutingLifts.RibbonFiltration
