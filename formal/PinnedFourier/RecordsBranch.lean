import PinnedFourier.RecordsStep

/-! The gain of one quarter of a child exponent. All costs are expressed
as fourth powers. The factor 2^31 accounts for the width of the mass
classes in eight positions. -/

open Finset
noncomputable section
namespace PinnedFourier.Records.Step
variable {α V β : Type*} (G : Step α V β) [DecidableEq α] [DecidableEq V] [DecidableEq β]

def loss : ℝ :=
  2^31 * ((G.net.tags.card : ℝ) * G.cap^G.depth)^4 * G.scale

/-- Mass information is imposed separately from the projection constraints. -/
structure Families (w : α → ℝ) (P Q : ℝ) : Prop where
  first : Family (G.tree.leaves G.depth G.root) w P Q
  free : ∀ i, Family (G.free i) w P Q

theorem count_four {S : Finset (Octet α)} (h : G.Located S)
    {B : ℝ} (hfirst : G.tree.count G.depth G.root ≤ B)
    (hfree : ∀ i, ((G.free i).card : ℝ) ≤ B) :
    (S.card : ℝ)^4 ≤ B^31 * ((G.net.tags.card : ℝ) * G.cap^G.depth)^4 * G.scale := by
  have hpi := pi_size hfree
  have hraw : (S.card : ℝ) ≤ B^7 * (G.net.tags.card : ℝ) * G.firstCost :=
    (G.count_raw h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpi (Nat.cast_nonneg _)) (G.firstCost_nonneg h))
  have hcost : G.firstCost^4 ≤ B^3 * (G.cap^G.depth)^4 * G.scale := by
    rw [firstCost,G.tree.tube_factor_four _ _ _ h.scale_nonneg]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (G.tree.count_nonneg _ _) hfirst 3) (by positivity)) h.scale_nonneg
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hraw 4).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left hcost (by positivity)).trans
  exact le_of_eq (by ring)

/-- The cardinal inequality for the actual tuples at a single coarse step. -/
theorem next_four {S : Finset (Octet α)} (h : G.Located S)
    {w : α → ℝ} {P Q : ℝ} (hw : G.Families w P Q) (hq : 0 < Q) :
    (S.card : ℝ)^4 * Q^31 ≤ P^31 * G.loss := by
  have hnum := G.count_four h (B := 2 * P / Q)
    (hw.first.card_bound hq) (fun i => (hw.free i).card_bound hq)
  refine (mul_le_mul_of_nonneg_right hnum (pow_nonneg hq.le 31)).trans ?_
  apply le_of_eq
  rw [div_pow,loss]
  field_simp

end PinnedFourier.Records.Step
