import EntropySlopes.MixedEnergy

/-!
# Fourth root triangle inequality without an ambient Haar integral

The selection step in the scale argument must use a subadditive score.
Here the fourth root of the *actual* weighted energy has this property.
-/

open Finset Real

noncomputable section

namespace EntropySlopes

section Norm

variable {α : Type*}

private def size (U : Finset α) (v : α → ℝ) := √(∑ i ∈ U, v i ^ 2)

private theorem size_sq (U : Finset α) (f : α → ℝ) :
    size U f ^ 2 = ∑ i ∈ U, f i ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

private theorem size_add (U : Finset α) (f g : α → ℝ) :
    size U (f+g) ≤ size U f + size U g := by
  have h : (∑ x ∈ U, f x * g x) ≤ size U f * size U g := by
    have h₁ := Real.sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq U f g)
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sum_nonneg fun x _ => sq_nonneg (f x))] at h₁
    exact (le_abs_self _).trans h₁
  apply (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr
  change (∑ i ∈ U, (f+g) i ^ 2) ≤ (size U f + size U g)^2
  rw [add_sq, size_sq, size_sq]
  simp only [Pi.add_apply, add_sq, sum_add_distrib, mul_assoc, ← mul_sum]
  linarith

end Norm

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def root (U : Finset G) (p : G → ℝ) := √(√(energy U p))

theorem root_nonneg (U : Finset G) (p : G → ℝ) : 0 ≤ root U p :=
  Real.sqrt_nonneg _

private theorem root_sq (U : Finset G) (p : G → ℝ) :
    root U p ^ 2 = size (sums U) (conv U p p) := Real.sq_sqrt (Real.sqrt_nonneg _)

theorem root_four (U : Finset G) (p : G → ℝ) :
    root U p ^ 4 = energy U p := by
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, root_sq, size_sq]
  rfl

private theorem mixed_size (U : Finset G) (p q : G → ℝ) :
    size (sums U) (conv U p q) ≤ root U p * root U q := by
  apply (Real.sqrt_le_left (mul_nonneg (root_nonneg _ _) (root_nonneg _ _))).mpr
  rw [mul_pow, root_sq, root_sq]
  have h := Real.sqrt_le_sqrt (energy_mixed U p q)
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (energy_nonneg U p)] at h
  exact (le_abs_self _).trans h

theorem root_add (U : Finset G) (p q : G → ℝ) :
    root U (p+q) ≤ root U p + root U q := by
  have hc : conv U (p+q) (p+q) =
       (conv U p p + conv U p q) + (conv U q p + conv U q q) := by
    funext t
    simp only [conv, Pi.add_apply, add_mul, mul_add, sum_add_distrib]
    abel
  apply (Real.sqrt_le_left (add_nonneg (root_nonneg _ _) (root_nonneg _ _))).mpr
  change size (sums U) (conv U (p+q) (p+q)) ≤ _
  rw [hc, add_sq, root_sq, root_sq]
  refine (size_add _ _ _).trans ((add_le_add (size_add _ _ _) (size_add _ _ _)).trans ?_)
  linarith only [mixed_size U p q, mixed_size U q p]

end EntropySlopes
