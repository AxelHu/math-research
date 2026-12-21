import CutOverlaps.RatioLabels

/-! For nonzero scalar letters, the same count vector
also recovers the unscaled product from the scaled one. -/

noncomputable section
open Finset MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Similarity

variable {A E : Type*} [MeasurableSpace A] [Nonempty A] [MeasurableSingletonClass A]
    [Fintype A] [AddCommMonoid E] [Module ℝ E]

theorem recover {r : A → ℝ} (live : ∀ a, r a ≠ 0) (U : A → Module.End ℝ E) (n : ℕ) :
    ((productLabel (parts r U) n).pair (counts A n)).refines (productLabel U n) := by
  intro x y h
  apply (product_eq _ n x y).mpr
  have eq := (product_eq (parts r U) n x y).mp h.1
  have t : tally n y = tally n x := by
    have hy := h.2
    rw [counts_at] at hy
    exact hy
  have same : (∏ i ∈ range n, r (y i)) = ∏ i ∈ range n, r (x i) := by
    rw [scalars,scalars,t]
  let k := ∏ i ∈ range n, r (x i)
  have ne : k ≠ 0 := prod_ne_zero_iff.mpr (fun _ _ => live _)
  apply LinearMap.ext
  intro z
  have e := DFunLike.congr_fun eq z
  rw [action,action,same] at e
  have cancel := congrArg (fun a : E => k⁻¹ • a) e
  change k⁻¹ • k • multiply U n y z = k⁻¹ • k • multiply U n x z at cancel
  simpa only [inv_smul_smul₀ ne] using cancel

end CutOverlaps.Dictionary.Similarity
