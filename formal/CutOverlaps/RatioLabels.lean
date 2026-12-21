import CutOverlaps.RatioProduct

/-! An exact product is determined by the unscaled
product and one count vector with indices between zero
and the original word length. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Similarity

variable {A E : Type*} [MeasurableSpace A] [Nonempty A] [MeasurableSingletonClass A]
    [Fintype A] [AddCommMonoid E] [Module ℝ E]

def counts (A : Type*) [MeasurableSpace A] [Nonempty A]
    [MeasurableSingletonClass A] [Fintype A] (n : ℕ) : Cells (Path A) :=
  Cells.byLabel (fun x => tally n (extend (block 0 n x)))
    (fun z => prefix_measurable (fun w => tally n (extend w) = z))
    (Set.finite_univ.subset (subset_univ _))

theorem counts_at (n : ℕ) (x : Path A) :
    (counts A n).atPoint x = {y | tally n y = tally n x} := by
  ext y
  have eq (z : Path A) : tally n (extend (block 0 n z)) = tally n z :=
    tally_depends n (read_extend (block 0 n z))
  change tally n (extend (block 0 n y)) = tally n (extend (block 0 n x)) ↔ _
  rw [eq,eq]
  rfl

theorem determine (r : A → ℝ) (U : A → Module.End ℝ E) (n : ℕ) :
    ((productLabel U n).pair (counts A n)).refines (productLabel (parts r U) n) := by
  intro x y h
  apply (product_eq _ n x y).mpr
  have u := (product_eq U n x y).mp h.1
  have t : tally n y = tally n x := by
    have hy := h.2
    rw [counts_at] at hy
    exact hy
  apply AddMonoidHom.ext
  intro z
  refine (action r U n y z).trans (Eq.trans ?_ (action r U n x z).symm)
  rw [u,scalars,scalars,t]

end CutOverlaps.Dictionary.Similarity
