import EntropyIncrements.Coordinate

/-!
# Equality for a packing of the coordinates of a product law
-/

noncomputable section
open Finset Real

namespace EntropyIncrements.Gauss

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
variable {Ω : I → Type*} {G : Type*} [AddCommGroup G]
variable {w : ∀ i, Ω i → ℝ} {X : ∀ i, Ω i → G}

theorem disjoint_from_pairs (L : Finset I → ℝ)
    (hp : ∀ (B : Bool → Finset I),
      (∀ i, (∑ j, if i ∈ B j then (1:ℝ) else 0) ≤ 1) →
      (∑ j, (1:ℝ) * shifted (L (B j))) ≤ shifted (L univ))
    (s : Finset I) (i : I) (hi : i ∉ s) :
    shifted (L s) + shifted (L {i}) ≤ shifted (L univ) := by
  let B (j : Bool) : Finset I := if j then s else {i}
  have hm (x : I) : (∑ j, if x ∈ B j then (1:ℝ) else 0) ≤ 1 := by
    by_cases hx : x = i
    · subst x
      rw [Fintype.sum_bool]
      simp [B,hi]
    simp only [Fintype.sum_bool,B,if_true,Bool.false_eq_true,if_false,mem_singleton,hx,add_zero]
    split <;> norm_num
  simpa only [Fintype.sum_bool,B,if_true,Bool.false_eq_true,if_false,one_mul] using hp B hm

/-- Pair testing is a second instance of the same product theorem
with the two disjoint blocks A and {i}. -/
theorem packing_equality (hw : ∀ i x, 0 < w i x) (hs : ∀ i, HasSum (w i) 1)
    (he : ∀ i, Summable (fun x => w i x * (-log (w i x))))
    {lam : J → ℝ} (block : J → Finset I)
    (A : RealData lam (subsetEntropy w X univ) (fun j => subsetEntropy w X (block j)))
    (hd : ∀ j, Differentiable ℝ (A.part j).M) (hh : 0 < subsetEntropy w X univ)
    (hp : ∀ (B : Bool → Finset I),
      (∀ i, (∑ j, if i ∈ B j then (1:ℝ) else 0) ≤ 1) →
      (∑ j, (1:ℝ) * shifted (subsetEntropy w X (B j))) ≤ shifted (subsetEntropy w X univ)) :
    (∑ j, lam j * shifted (subsetEntropy w X (block j))) = shifted (subsetEntropy w X univ) ↔
      RealData.activeWeight lam (fun j => subsetEntropy w X (block j)) = 1 ∧
      ∀ j, 0 < lam j → 0 < subsetEntropy w X (block j) → containsRandom X (block j) := by
  rw [A.equality hh hd]
  refine and_congr_right fun _ => ?_
  have hi (j : J) := full_iff_contains X hw hs he (block j)
    (disjoint_from_pairs (subsetEntropy w X) hp (block j))
  exact ⟨fun h j hl hs' => (hi j).mp (h j hl hs'),fun h j hl hs' =>
    (hi j).mpr (h j hl hs')⟩

end EntropyIncrements.Gauss
