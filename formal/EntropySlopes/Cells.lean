import EntropySlopes.EnergyRoot

/-!
# Cell masses and the scale score

The ambient finite population carries arbitrary real weights.
A map to an abelian group labels its cells. All restrictions keep
the original cell labels, including possible zero-weight labels.
-/

open Finset Real

noncomputable section

namespace EntropySlopes

variable {α G : Type*} [DecidableEq α] [AddCommGroup G] [DecidableEq G]
variable {μ : α → ℝ} {f : α → G} {E S : Finset α} {L : ℝ}

omit [DecidableEq α] [AddCommGroup G] in
theorem push_nonneg (hμ : ∀ x, 0 ≤ μ x) (E : Finset α) (f : α → G) (y : G) :
    0 ≤ push μ E f y := mass_nonneg hμ _

omit [DecidableEq α] [AddCommGroup G] in
theorem push_mono (hμ : ∀ x, 0 ≤ μ x) (h : S ⊆ E) (f : α → G) (y : G) :
    push μ S f y ≤ push μ E f y :=
  mass_mono hμ (filter_subset_filter _ h)

omit [DecidableEq α] [AddCommGroup G] in
theorem mass_preimage (μ : α → ℝ) (E : Finset α) (f : α → G) (D : Finset G) :
    mass μ (E.filter fun x => f x ∈ D) = mass (push μ E f) D :=
  (sum_fiberwise_eq_sum_filter E D f μ).symm

omit [AddCommGroup G] in
theorem push_sdiff (h : S ⊆ E) :
    push μ (E \ S) f + push μ S f = push μ E f := by
  funext y
  simp only [Pi.add_apply, push]
  have ht : ((E \ S).filter fun x => f x = y) =
      (E.filter fun x => f x = y) \ (S.filter fun x => f x = y) := by
    ext x
    simp only [mem_filter, mem_sdiff]
    tauto
  rw [ht]
  exact mass_sdiff (filter_subset_filter _ h)

variable [Fintype α]

/-- All cell labels, including those not used by a particular restriction. -/
def labels {β : Type*} [DecidableEq β] (f : α → β) := univ.image f

omit [DecidableEq α] [AddCommGroup G] in
theorem mass_push (μ : α → ℝ) (E : Finset α) (f : α → G) :
    mass (push μ E f) (labels f) = mass μ E := by
  rw [← mass_preimage]
  have h : (E.filter fun x => f x ∈ labels f) = E := by
    exact filter_true_of_mem fun x _ => mem_image_of_mem f (mem_univ x)
  rw [h]

/-- A bound on each cell of the original population, before restriction. -/
def Cap (μ : α → ℝ) (f : α → G) (L : ℝ) : Prop :=
  ∀ z, push μ univ f z * L ≤ 1

omit [DecidableEq α] [AddCommGroup G] in
theorem Cap.restrict (h : Cap μ f L) (hμ : ∀ x, 0 ≤ μ x)
    (hL : 0 ≤ L) (S : Finset α) (z : G) :
    push μ S f z * L ≤ 1 :=
  (mul_le_mul_of_nonneg_right (push_mono hμ (subset_univ S) f z) hL).trans (h z)

/-- Normalized additive energy on one level. -/
def cellEnergy (μ : α → ℝ) (f : α → G) (L : ℝ) (E : Finset α) : ℝ :=
  energy (labels f) (push μ E f) * L

/-- Fourth root of the normalized energy, used before removing pieces. -/
def score (μ : α → ℝ) (f : α → G) (L : ℝ) (E : Finset α) : ℝ :=
  root (labels f) (push μ E f) * √(√L)

omit [DecidableEq α] in
theorem score_nonneg (μ : α → ℝ) (f : α → G) (L : ℝ) (E : Finset α) :
    0 ≤ score μ f L E := mul_nonneg (root_nonneg _ _) (Real.sqrt_nonneg _)

omit [DecidableEq α] in
theorem score_four (hL : 0 ≤ L) (μ : α → ℝ) (f : α → G) (E : Finset α) :
    score μ f L E ^ 4 = cellEnergy μ f L E := by
  have hl : (√(√L))^4 = L := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hL]
  rw [score, mul_pow, hl, root_four, cellEnergy]

theorem score_split (h : S ⊆ E) :
    score μ f L E ≤ score μ f L (E \ S) + score μ f L S := by
  unfold score
  rw [← add_mul, ← push_sdiff (μ := μ) (f := f) h]
  exact mul_le_mul_of_nonneg_right (root_add _ _ _) (Real.sqrt_nonneg _)

omit [DecidableEq α] in
theorem cellEnergy_le (hμ : ∀ x, 0 ≤ μ x) (hL : 0 ≤ L) (h : Cap μ f L)
    (E : Finset α) : cellEnergy μ f L E ≤ mass μ E ^ 3 := by
  unfold cellEnergy
  apply (energy_bound (push_nonneg hμ E f) (h.restrict hμ hL E)).trans_eq
  rw [mass_push]

end EntropySlopes
