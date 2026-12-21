import EntropyIncrements.Product.Basic

/-!
# Fractional packing of conditional variances

For a fixed function let `E s` be the second moment of the projection onto
the coordinates in `s`. Projecting a martingale difference onto a block
intersects both conditioning sets with that block and cannot increase the
second moment. Adding one coordinate at a time therefore charges its full
increment at most once, even for overlapping blocks and unequal weights.
-/

noncomputable section

open Finset

namespace EntropyIncrements.Gauss

variable {I : Type*} [Fintype I] [DecidableEq I]
  {Ω : I → Type*} [∀ i, Fintype (Ω i)] {w : ∀ i, Ω i → ℝ}

/-- Pythagoras for two nested sets of retained coordinates. -/
theorem proj_sq_diff (hsum : ∀ i, ∑ x, w i x = 1) {s t : Finset I}
    (hst : s ⊆ t) (f : (∀ i, Ω i) → ℝ) :
    (∑ a, weight w a * (proj w t f a - proj w s f a)^2) =
      (∑ a, weight w a * proj w t f a ^ 2) - ∑ a, weight w a * proj w s f a ^ 2 := by
  have htest := proj_test hsum s (proj w t f) (proj w s f) (proj_depends w s f)
  rw [proj_inter hsum, inter_eq_left.mpr hst] at htest
  calc
    _ = (∑ a, weight w a * proj w t f a ^ 2) + (∑ a, weight w a * proj w s f a ^ 2) -
          2 * ∑ a, weight w a * proj w t f a * proj w s f a := by
        rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun a _ => ?_
        ring
    _ = _ := by
        rw [← htest]
        simp only [sq, mul_assoc]
        ring

theorem proj_sq_mono (hw : ∀ i x, 0 < w i x) (hsum : ∀ i, ∑ x, w i x = 1)
    {s t : Finset I} (hst : s ⊆ t) (f : (∀ i, Ω i) → ℝ) :
    (∑ a, weight w a * proj w s f a ^ 2) ≤ ∑ a, weight w a * proj w t f a ^ 2 := by
  rw [← sub_nonneg, ← proj_sq_diff hsum hst]
  exact sum_nonneg fun a _ => mul_nonneg (weight_pos hw a).le (sq_nonneg _)

theorem proj_sq_le (hw : ∀ i x, 0 < w i x) (hsum : ∀ i, ∑ x, w i x = 1)
    (s : Finset I) (f : (∀ i, Ω i) → ℝ) :
    (∑ a, weight w a * proj w s f a ^ 2) ≤ ∑ a, weight w a * f a ^ 2 := by
  simpa only [proj_univ hsum] using proj_sq_mono hw hsum (subset_univ s) f

/-- Restricting the retained coordinates to a block can only decrease
the increment of the second moment from `s` to `t`. -/
theorem proj_inter_increment_le (hw : ∀ i x, 0 < w i x) (hsum : ∀ i, ∑ x, w i x = 1)
    (b : Finset I) {s t : Finset I} (hst : s ⊆ t) (f : (∀ i, Ω i) → ℝ) :
    (∑ a, weight w a * proj w (b ∩ t) f a ^ 2) - (∑ a, weight w a * proj w (b ∩ s) f a ^ 2)
      ≤ (∑ a, weight w a * proj w t f a ^ 2) - ∑ a, weight w a * proj w s f a ^ 2 := by
  let d := fun a => proj w t f a - proj w s f a
  have hd : proj w b d = fun a => proj w (b ∩ t) f a - proj w (b ∩ s) f a := by
    rw [← proj_inter hsum b t, ← proj_inter hsum b s]
    funext a
    simp only [d, proj, mul_sub, sum_sub_distrib]
  rw [← proj_sq_diff hsum (inter_subset_inter_left hst), ← proj_sq_diff hsum hst]
  simpa only [hd] using proj_sq_le hw hsum b d

variable {J : Type*} [Fintype J]

omit [Fintype I] in
/-- At each step the blocks containing the new coordinate contribute at
most its total increment times the sum of their weights. -/
private theorem pack_increments (E : Finset I → ℝ) (hmono : Monotone E)
    (hinc : ∀ (b : Finset I) {s t : Finset I}, s ⊆ t → E (b ∩ t) - E (b ∩ s) ≤ E t - E s)
    (block : J → Finset I) (lam : J → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hpack : ∀ i, (∑ j, if i ∈ block j then lam j else 0) ≤ 1) (s : Finset I) :
    (∑ j, lam j * (E (block j ∩ s) - E ∅)) ≤ E s - E ∅ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    have hst := subset_insert i s
    calc
      _ ≤ ∑ j, (lam j * (E (block j ∩ s) - E ∅) +
            (if i ∈ block j then lam j else 0) * (E (insert i s) - E s)) := by
          refine sum_le_sum fun j _ => ?_
          by_cases hj : i ∈ block j
          · rw [if_pos hj, ← mul_add]
            refine mul_le_mul_of_nonneg_left ?_ (hlam j)
            linarith only [hinc (block j) hst]
          · rw [if_neg hj, inter_insert_of_notMem hj, zero_mul, add_zero]
      _ ≤ (E s - E ∅) + (E (insert i s) - E s) := by
          rw [sum_add_distrib, ← sum_mul]
          exact add_le_add ih (mul_le_of_le_one_left (sub_nonneg.mpr (hmono hst)) (hpack i))
      _ = _ := by ring

/-- Fractional variance drop for arbitrary functions on a finite product.
Each coordinate may have its own alphabet and probability law. The blocks
may overlap and need not saturate any of the packing constraints. -/
theorem proj_variance_packing (hw : ∀ i x, 0 < w i x) (hsum : ∀ i, ∑ x, w i x = 1)
    (block : J → Finset I) (lam : J → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hpack : ∀ i, (∑ j, if i ∈ block j then lam j else 0) ≤ 1)
    (f : (∀ i, Ω i) → ℝ) :
    (∑ j, lam j * ∑ a, weight w a * (proj w (block j) f a - ∑ b, weight w b * f b)^2)
      ≤ (∑ a, weight w a * f a ^ 2) - (∑ a, weight w a * f a)^2 := by
  let E := fun s => ∑ a, weight w a * proj w s f a ^ 2
  have hmono : Monotone E := fun _ _ hst => proj_sq_mono hw hsum hst f
  have hinc (b : Finset I) {s t : Finset I} (hst : s ⊆ t) :
      E (b ∩ t) - E (b ∩ s) ≤ E t - E s :=
    proj_inter_increment_le hw hsum b hst f
  calc
    _ = ∑ j, lam j * (E (block j ∩ univ) - E ∅) := by
        refine sum_congr rfl fun j _ => ?_
        rw [inter_univ]
        exact congrArg (lam j * ·) (by
          simpa only [proj_empty] using proj_sq_diff hsum (empty_subset (block j)) f)
    _ ≤ E univ - E ∅ := pack_increments E hmono hinc block lam hlam hpack univ
    _ = _ := by
        simp only [E, proj_univ hsum, proj_empty, ← sum_mul, weight_sum hsum, one_mul]

end EntropyIncrements.Gauss
