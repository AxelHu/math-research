import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative equality in the Hilbert space mean inequality

The weights, vectors and envelopes may vary with the observation.
The envelope is normalized by its weighted root mean square.
-/

namespace DerivativeDecay

noncomputable section

open scoped RealInnerProductSpace

variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One normalized evaluation of a twisted average. -/
structure Row (J E : Type*) [Fintype J] [NormedAddCommGroup E] where
  p : J → ℝ
  v : J → E
  h : J → ℝ
  pos : ∀ j, 0 < p j
  total : ∑ j, p j = 1
  bound : ∀ j, ‖v j‖ ≤ h j
  square : ∑ j, p j * h j ^ 2 ≤ 1

namespace Row

variable (R : Row J E)

def mean : E := ∑ j, R.p j • R.v j

theorem mean_le : ‖R.mean‖ ≤ ∑ j, R.p j * R.h j := by
  unfold mean
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (R.pos j).le]
  exact mul_le_mul_of_nonneg_left (R.bound j) (R.pos j).le

theorem centered_identity :
    ∑ j, R.p j * ‖R.v j - R.mean‖ ^ 2 =
      (∑ j, R.p j * ‖R.v j‖ ^ 2) - ‖R.mean‖ ^ 2 := by
  have hi : ∑ j, R.p j * ⟪R.v j, R.mean⟫ = ‖R.mean‖ ^ 2 := by
    conv_rhs => rw [← real_inner_self_eq_norm_sq, mean, sum_inner]
    simp only [real_inner_smul_left, mean]
  calc
    _ = (∑ j, R.p j * ‖R.v j‖ ^ 2) -
          2 * (∑ j, R.p j * ⟪R.v j, R.mean⟫) +
          (∑ j, R.p j) * ‖R.mean‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_sub_sq_real]
      ring
    _ = _ := by rw [hi, R.total]; ring

omit [InnerProductSpace ℝ E] in
theorem energy_le : ∑ j, R.p j * ‖R.v j‖ ^ 2 ≤ 1 := by
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) R.square
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (R.bound j) 2)
    (R.pos j).le

theorem centered_le (j : J) : R.p j * ‖R.v j - R.mean‖ ^ 2 ≤ 1 - ‖R.mean‖ ^ 2 := by
  calc
    _ ≤ ∑ i, R.p i * ‖R.v i - R.mean‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => R.p i * ‖R.v i - R.mean‖ ^ 2)
        (fun i _ => mul_nonneg (R.pos i).le (sq_nonneg _)) (Finset.mem_univ j)
    _ ≤ _ := by rw [R.centered_identity]; linarith [R.energy_le]

theorem mean_norm_le_one : ‖R.mean‖ ≤ 1 := by
  have h : 0 ≤ ∑ i, R.p i * ‖R.v i - R.mean‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (R.pos i).le (sq_nonneg _)
  rw [R.centered_identity] at h
  nlinarith [R.energy_le]

theorem envelope_le (j : J) : R.p j * (R.h j - 1) ^ 2 ≤ 2 * (1 - ‖R.mean‖) := by
  calc
    _ ≤ ∑ i, R.p i * (R.h i - 1) ^ 2 :=
      Finset.single_le_sum (f := fun i => R.p i * (R.h i - 1) ^ 2)
        (fun i _ => mul_nonneg (R.pos i).le (sq_nonneg _)) (Finset.mem_univ j)
    _ = (∑ i, R.p i * R.h i ^ 2) - 2 * (∑ i, R.p i * R.h i) + ∑ i, R.p i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := by linarith [R.total, R.square, R.mean_le]

theorem near_equality {a η : ℝ} (j : J) (ha : 0 ≤ a)
    (hp : 2 * η ≤ R.p j * a ^ 2) (hq : 1 - η ≤ ‖R.mean‖) :
    ‖R.v j - R.mean‖ ≤ a ∧ R.h j ≤ 1 + a := by
  have hv : ‖R.v j - R.mean‖ ^ 2 ≤ a ^ 2 := by
    apply le_of_mul_le_mul_left _ (R.pos j)
    nlinarith [R.centered_le j, sq_nonneg (1 - ‖R.mean‖)]
  have hh : (R.h j - 1) ^ 2 ≤ a ^ 2 := by
    apply le_of_mul_le_mul_left _ (R.pos j)
    linarith [R.envelope_le j]
  exact ⟨(sq_le_sq₀ (norm_nonneg _) ha).mp hv, by
    have h := (sq_le_sq.mp hh)
    rw [abs_of_nonneg ha] at h
    linarith [(abs_le.mp h).2]⟩

end Row

end
end DerivativeDecay
