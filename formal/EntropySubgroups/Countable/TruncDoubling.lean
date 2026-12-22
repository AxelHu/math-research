import EntropySubgroups.Countable.Defs
import EntropySubgroups.Cover.Blocks

/-!
# Entropy doubling under finite restrictions

The pair of independent restricted labels is the restriction of the pair
to the square of the cut. This compares the entropy of the doubled signal
even when its fibres contain many distinct pairs.
-/

noncomputable section

open Finset Filter Real
open scoped Topology
open EntropyIncrements.Gauss

namespace EntropySubgroups

section Label

variable {α β G : Type*}

/-- Reindexing both the label mass and the output preserves entropy. -/
theorem trunc_entropy_reindex [Fintype α] [Fintype β] (e : α ≃ β)
    (p : β → ℝ) (Y : β → G) :
    discreteEntropy p Y = discreteEntropy (fun a => p (e a)) (fun a => Y (e a)) := by
  apply Cover.SameLaw.entropy
  exact fun F => (e.sum_comp (fun b => p b * F (Y b))).symm

variable {p : α → ℝ} {s : ℕ → Finset α}

private theorem pair_hasSum (hs : HasSum p 1) :
    HasSum (fun z : α × α => p z.1 * p z.2) 1 := by
  simpa only [one_mul] using
    hs.mul hs (summable_mul_of_summable_norm hs.summable.norm hs.summable.norm)

private theorem pair_summable (hp : ∀ x, 0 < p x) (hs : HasSum p 1)
    (he : Summable (fun x => p x * (-log (p x)))) :
    Summable (fun z : α × α => p z.1 * p z.2 * (-log (p z.1 * p z.2))) := by
  have h₁ := summable_mul_of_summable_norm he.norm hs.summable.norm
  have h₂ := summable_mul_of_summable_norm hs.summable.norm he.norm
  refine (h₁.add h₂).congr fun z => ?_
  simp only [log_mul (hp z.1).ne' (hp z.2).ne']
  ring

private def squareEquiv (b : Finset α) : (↥b × ↥b) ≃ ↥(b ×ˢ b) where
  toFun a := ⟨(a.1.1, a.2.1), mem_product.mpr ⟨a.1.2, a.2.2⟩⟩
  invFun z := (⟨z.1.1, (mem_product.mp z.2).1⟩, ⟨z.1.2, (mem_product.mp z.2).2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem square_weight (p : α → ℝ) (b : Finset α) (a : ↥b × ↥b) :
    cutWeight (fun z : α × α => p z.1 * p z.2) (b ×ˢ b) (squareEquiv b a) =
      cutWeight p b a.1 * cutWeight p b a.2 := by
  have hm : (∑ z ∈ b ×ˢ b, p z.1 * p z.2) = (∑ x ∈ b, p x) * (∑ y ∈ b, p y) := by
    rw [sum_product, sum_mul]
    simp only [mul_sum]
  rw [cutWeight, hm, mul_div_mul_comm]
  rfl

variable [AddCommGroup G]

private theorem square_entropy (p : α → ℝ) (b : Finset α) (Y : α → G) :
    discreteEntropy (cutWeight (fun z : α × α => p z.1 * p z.2) (b ×ˢ b))
      (fun z => Y z.1.1 + Y z.1.2) =
    discreteEntropy (fun a : ↥b × ↥b => cutWeight p b a.1 * cutWeight p b a.2)
      (fun a => Y a.1.1 + Y a.2.1) := by
  rw [trunc_entropy_reindex (squareEquiv b)]
  simp only [square_weight]
  rfl

/-- Arbitrary increasing cuts of a single label space may start empty. -/
theorem cut_single_doubling_tendsto (hp : ∀ x, 0 < p x) (hs : HasSum p 1)
    (he : Summable (fun x => p x * (-log (p x))))
    (hmono : Monotone s) (hcover : ∀ x, ∃ n, x ∈ s n) (Y : α → G) :
    Tendsto (fun n => doubling (cutWeight p (s n)) (fun a => Y a.1))
      atTop (𝓝 (countableDoubling p Y)) := by
  have hm : Monotone (fun n => s n ×ˢ s n) :=
    fun _ _ h => product_subset_product (hmono h) (hmono h)
  have hc (z : α × α) : ∃ n, z ∈ s n ×ˢ s n := by
    obtain ⟨i, hi⟩ := hcover z.1
    obtain ⟨j, hj⟩ := hcover z.2
    exact ⟨max i j, mem_product.mpr
      ⟨hmono (le_max_left i j) hi, hmono (le_max_right i j) hj⟩⟩
  have h₂ := discreteEntropy_tendsto_countableEntropy
    (fun z : α × α => p z.1 * p z.2) (fun z => Y z.1 + Y z.2)
    (fun z => mul_pos (hp z.1) (hp z.2)) (pair_hasSum hs) (pair_summable hp hs he)
    (fun n => s n ×ˢ s n) hm hc
  have h₁ := discreteEntropy_tendsto_countableEntropy p Y hp hs he s hmono hcover
  refine (h₂.sub h₁).congr' (Eventually.of_forall fun n => ?_)
  exact congrArg (· - discreteEntropy (cutWeight p (s n)) (fun a => Y a.1))
    (square_entropy p (s n) Y)

end Label

section Product

variable {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
  {w : ∀ i, Ω i → ℝ} {s : ∀ i, ℕ → Finset (Ω i)} {G : Type*} [AddCommGroup G]

theorem trunc_box_doubling (w : ∀ i, Ω i → ℝ) (s : ∀ i, ℕ → Finset (Ω i))
    (n : ℕ) (X : ∀ i, Ω i → G) :
    doubling (cutWeight (weight w) (box s n)) (fun a => Cover.Y X a.1) =
      doubling (weight (fun i => cutWeight (w i) (s i n)))
        (Cover.Y (fun i (x : ↥(s i n)) => X i x.1)) := by
  unfold doubling gain
  rw [trunc_entropy_reindex (Equiv.prodCongr (boxEquiv s n) (boxEquiv s n)),
    trunc_entropy_reindex (boxEquiv s n)]
  simp only [Equiv.prodCongr_apply, Prod.map, cutWeight, box_cutWeight]
  rfl

/-- The finite product uses the same cut for both copies at every coordinate. -/
theorem cut_doubling_tendsto (hw : ∀ i x, 0 < w i x) (hs : ∀ i, HasSum (w i) 1)
    (he : ∀ i, Summable (fun x => w i x * (-log (w i x))))
    (hmono : ∀ i, Monotone (s i)) (hcover : ∀ i x, ∃ n, x ∈ s i n)
    (X : ∀ i, Ω i → G) :
    Tendsto (fun n => doubling (weight (fun i => cutWeight (w i) (s i n)))
      (Cover.Y (fun i (x : ↥(s i n)) => X i x.1)))
      atTop (𝓝 (countableDoubling (weight w) (Cover.Y X))) := by
  have h := cut_single_doubling_tendsto (weight_pos hw) (weight_hasSum hw hs)
    (weight_entropy_summable hw hs he) (box_mono hmono) (box_cover hmono hcover) (Cover.Y X)
  exact h.congr' (Eventually.of_forall fun n => trunc_box_doubling w s n X)

end Product

end EntropySubgroups
