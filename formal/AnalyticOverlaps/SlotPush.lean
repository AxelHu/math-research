import AnalyticOverlaps.SlotUncertainty

/-! Aggregate spellings that give exactly the same product. The guard
words and all information about them remain unchanged. -/

noncomputable section
namespace AnalyticOverlaps.Slot
open Finset
open scoped Classical

variable {X A C Y G : Type*} {k : ℕ}
variable [Fintype X] {w : X → ℝ} {π : X → A}

def push (π : X → A) (w : X → ℝ) (a : A) : ℝ :=
  ∑ x, if π x = a then w x else 0

lemma push_at (hw : ∀ x, 0 < w x) (π : X → A) (x : X) : w x ≤ push π w (π x) := by
  simpa only [push, mass, cell, sum_filter] using mass_ge hw π x

lemma push_min (hw : ∀ x, 0 < w x) {m : ℝ} (hmin : ∀ x, m ≤ w x)
    (hπ : Function.Surjective π) (a : A) : m ≤ push π w a := by
  obtain ⟨x, rfl⟩ := hπ a
  exact (hmin x).trans (push_at hw π x)

lemma push_pos (hw : ∀ x, 0 < w x) (hπ : Function.Surjective π) (a : A) :
    0 < push π w a := by
  obtain ⟨x, rfl⟩ := hπ a
  exact (hw x).trans_le (push_at hw π x)

variable [Fintype A]

lemma push_mean (π : X → A) (w : X → ℝ) (f : A → ℝ) :
    ∑ a, push π w a * f a = ∑ x, w x * f (π x) := by
  simp only [push, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

lemma push_total (π : X → A) (hw1 : ∑ x, w x = 1) :
    ∑ a, push π w a = 1 := by
  simpa only [mul_one, hw1] using push_mean π w (fun _ => 1)

lemma push_mass (π : X → A) (w : X → ℝ) (c : A → C) (x : X) :
    mass (push π w) c (π x) = mass w (c ∘ π) x := by
  simpa only [mass, cell, sum_filter, Function.comp_apply, mul_ite, mul_one, mul_zero]
    using push_mean π w (fun a => if c a = c (π x) then 1 else 0)

/-- The conditional information of labels of a product is unchanged
whether the probabilities are accumulated before or after labelling. -/
theorem push_entropy (π : X → A) (w : X → ℝ) (b : A → Y) (c : A → C) :
    entropy (push π w) b c = entropy w (b ∘ π) (c ∘ π) := by
  simp only [entropy, push_mean π w (surprise (push π w) b c)]
  simp only [surprise, push_mass, Function.comp_def]

omit [Fintype A] in
/-- Applying the same product map coordinatewise preserves independence. -/
theorem push_row (π : X → A) (w : X → ℝ) (k : ℕ) :
    push (fun r : Row X k => π ∘ r) (wordLaw w k) = wordLaw (push π w) k := by
  funext s
  let f := fun (i : Fin k) (x : X) => if π x = s i then w x else 0
  change _ = ∏ i, ∑ x, f i x
  rw [Fintype.prod_sum (κ := fun _ : Fin k => X) f]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : ∀ i, π (r i) = s i <;>
    simp only [f, Fintype.prod_ite_zero, wordLaw, funext_iff, Function.comp_apply, h,
      if_true, if_false, implies_true]

omit [Fintype X] [Fintype A] in
def products (π : X → A) (v : Sample X G k) : Sample A G k :=
  (π ∘ v.1, v.2)

variable [Fintype G]

omit [Fintype A] in
theorem push_joint (π : X → A) (w : X → ℝ) (q : G → ℝ) (k : ℕ) :
    push (products π) (law w q k) = law (push π w) q k := by
  funext v
  rw [push, Fintype.sum_prod_type]
  change _ = wordLaw (push π w) k v.1 * q v.2
  rw [← push_row, push, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rcases v with ⟨s,g⟩
  by_cases h : π ∘ r = s <;> simp [products, law, h]

theorem push_observed {Z : Type*} (π : X → A) (w : X → ℝ) (q : G → ℝ)
    (z : Sample A G k → Z) (c : A → C) :
    entropy (law (push π w) q k) z (report c) =
      entropy (law w q k) (z ∘ products π) (report (c ∘ π)) := by
  rw [← push_joint, push_entropy]
  rfl

end AnalyticOverlaps.Slot
