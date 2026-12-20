import VariationTests.Center

/-! The innovation variance is bounded by the diagonal of the kernel. -/

noncomputable section
namespace VariationTests
open Finset Real
open scoped InnerProductSpace

variable {Ω D Y E : Type*} [Fintype Ω] [Fintype D] [Fintype Y]
  [DecidableEq Y] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {w : Ω → ℝ} {y : ℕ → Ω → Y} {d : ℕ → Ω → D}

theorem sum_orthogonal (w : Ω → ℝ) (M : ℕ → Ω → E)
    (zero : ∀ i < n, ∀ j < n, i < j →
      ∑ x, w x * ⟪M i x, M j x⟫_ℝ = 0) :
    ∑ x, w x * ‖∑ i ∈ range n, M i x‖ ^ 2 =
      ∑ i ∈ range n, ∑ x, w x * ‖M i x‖ ^ 2 := by
  have h (i j : ℕ) (hi : i < n) (hj : j < n) (hne : j ≠ i) :
      ∑ x, w x * ⟪M i x, M j x⟫_ℝ = 0 := by
    rcases lt_or_gt_of_ne hne with hji | hij
    · simpa only [real_inner_comm (M i _) (M j _)] using zero j hj i hi hji
    · exact zero i hi j hj hij
  calc
    _ = ∑ x, ∑ i ∈ range n, ∑ j ∈ range n, w x * ⟪M i x, M j x⟫_ℝ := by
      refine sum_congr rfl fun x _ => ?_
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum, mul_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_comm, sum_eq_single_of_mem i hi (fun j hj hne =>
        h i j (mem_range.mp hi) (mem_range.mp hj) hne)]
      simp only [real_inner_self_eq_norm_sq]

theorem Refines.innovation (h : Refines n y d) (hw : ∀ x, 0 ≤ w x)
    (u : D → ℝ) (v : ℕ → Y → D → E) (L : ℝ)
    (diag : ∀ i < n, ∀ s a, ‖v i s a‖ ^ 2 ≤ L) :
    (∑ x, w x * ‖∑ i ∈ range n, residual w y d u v i x‖ ^ 2) ≤
      n * L * ∑ x, w x := by
  rw [sum_orthogonal w _ (fun _ _ _ hj hij => h.noise_pair hw u v hij hj)]
  calc
    _ ≤ ∑ _i ∈ range n, L * ∑ x, w x := by
      refine sum_le_sum fun i hi =>
        (project_energy hw (y (i+1)) (d i) u (v i)).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [mul_comm L]
      exact mul_le_mul_of_nonneg_left (diag i (mem_range.mp hi) _ _) (hw x)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]

end VariationTests
