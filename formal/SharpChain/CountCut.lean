import SharpChain.Cuts

noncomputable section

namespace SharpChain

open scoped Classical

theorem outsideCount_cast {X : Type*} [Fintype X] (p : X → Prop) :
    (outsideCount p : ℝ) = ∑ x, cell (¬ p x) := by
  simp only [outsideCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one,
    cell]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : p x <;> simp [h]

variable {α : Type*} {K V : Finset α} {r : α → ℕ} {w : α → ℝ} {i : ℕ} {a b : ℝ}

theorem slice_sum (f : α → ℝ) :
    ∑ x : slice V r w i a, f x.val =
      ∑ x ∈ level V r i, cell (a ≤ w x) * f x := by
  rw [← Finset.sum_subtype (slice V r w i a) (fun _ => Iff.rfl) f, slice_eq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  simp [cell, ite_mul]

def charged (V : Finset α) (r : α → ℕ) (w : α → ℝ) (i : ℕ)
    (s : α → ℝ) (a b : ℝ) : ℝ :=
  ∑ x ∈ level V r i, cell (a ≤ w x) * cell (b ≤ s x)

variable [PartialOrder α] (W : ∀ x ∈ V, Window K x)

def upValue (r : α → ℕ) (w : α → ℝ) (x : α) : ℝ :=
  if hx : x ∈ V then (W x hx).up r V w else 0

def downValue (r : α → ℕ) (w : α → ℝ) (x : α) : ℝ :=
  if hx : x ∈ V then (W x hx).down r V w else 0

theorem low_count :
    (outsideCount (sliceLow V r w i a b W) : ℝ) = charged V r w i (upValue W r w) a b := by
  rw [outsideCount_cast, charged, ← slice_sum (fun x => cell (b ≤ upValue W r w x))]
  apply Finset.sum_congr rfl
  intro x _
  simp only [sliceLow, not_lt, upValue, dif_pos (slice_spec x).1]

theorem high_count :
    (outsideCount (sliceHigh V r w i a b W) : ℝ) =
      charged V r w (i+1) (downValue W r w) b a := by
  rw [outsideCount_cast, charged, ← slice_sum (fun x => cell (a ≤ downValue W r w x))]
  apply Finset.sum_congr rfl
  intro y _
  simp only [sliceHigh, not_lt, downValue, dif_pos (slice_spec y).1]

def pairCut (V : Finset α) (r : α → ℕ) (w : α → ℝ) (i : ℕ) (a b : ℝ) : ℝ :=
  ∑ x ∈ level V r i, ∑ y ∈ level V r (i+1),
    (cell (a ≤ w x) * cell (b ≤ w y)) * cell (¬ x < y)

theorem pair_count :
    (missingCount (sliceEdge V r w i a b) : ℝ) = pairCut V r w i a b := by
  rw [missingCount, Nat.cast_sum]
  calc
    _ = ∑ x : slice V r w i a, ∑ y : slice V r w (i+1) b, cell (¬ x.val < y.val) :=
      Finset.sum_congr rfl fun x _ => outsideCount_cast (sliceEdge V r w i a b x)
    _ = _ := by
      rw [slice_sum (fun x => ∑ y : slice V r w (i+1) b, cell (¬ x < y.val)), pairCut]
      apply Finset.sum_congr rfl
      intro x _
      rw [slice_sum (fun y => cell (¬ x < y)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => (mul_assoc _ _ _).symm

theorem cut_estimate (hK : LinearSet K) (hr : RectRank r)
    (i : ℕ) (a b : ℝ) (w : α → ℝ) :
    89/100 * cut V r w i a * cut V r w (i+1) b -
        kernel (cut V r w i a) (cut V r w (i+1) b) ≤
      pairCut V r w i a b + (charged V r w i (upValue W r w) a b +
        charged V r w (i+1) (downValue W r w) b a) := by
  rw [← pair_count, ← low_count W, ← high_count W]
  exact threshold_edges W hK hr i a b w

end SharpChain
