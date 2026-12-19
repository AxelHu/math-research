import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! A uniform cofactor estimate and a quantitative way to see a
nonzero maximal minor in an arbitrary frequency direction. -/
noncomputable section
namespace MovingExceptions.Strips
open Matrix Finset

variable {k : ℕ} {B L h u : ℝ}

theorem cofactor_bound (k : ℕ) (B : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ M : Matrix (Fin k) (Fin k) ℝ,
      (∀ i j, |M i j| ≤ B) → ∀ i j, |M.adjugate i j| ≤ L := by
  let C := Set.Icc (fun _ _ : Fin k => -B) (fun _ _ => B)
  let f : (Fin k → Fin k → ℝ) → Matrix (Fin k) (Fin k) ℝ := Matrix.of
  have hf : Continuous f := continuous_matrix fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  have hC : IsCompact C := isCompact_Icc
  choose b hb using fun i j => hC.exists_bound_of_continuousOn
    (hf.matrix_adjugate.matrix_elem i j).continuousOn
  obtain ⟨L,hL⟩ := Finite.exists_le (fun a : Fin k × Fin k => b a.1 a.2)
  refine ⟨max 1 L,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro M hM i j
  have hm : (fun i j => M i j) ∈ C :=
    ⟨fun i j => (abs_le.mp (hM i j)).1,fun i j => (abs_le.mp (hM i j)).2⟩
  have hb' := hb i j _ hm
  rw [Real.norm_eq_abs] at hb'
  exact hb'.trans ((hL (i,j)).trans (le_max_right _ _))

theorem det_frequency (M : Matrix (Fin k) (Fin k) ℝ) (θ : Fin k → ℝ)
    (i : Fin k) (hl : 0 < h) (hi : h ≤ |θ i|)
    (hA : ∀ a b, |M.adjugate a b| ≤ L) (hu : 0 ≤ u)
    (hθ : ∀ j, |∑ a, θ a * M a j| ≤ u) :
    |M.det| ≤ (k * L / h) * u := by
  have heq : (∑ j, (∑ a, θ a * M a j) * M.adjugate j i) = M.det * θ i := by
    change ((θ ᵥ* M) ᵥ* M.adjugate) i = _
    rw [vecMul_vecMul,mul_adjugate,vecMul_smul,vecMul_one,Pi.smul_apply,smul_eq_mul]
  apply le_of_mul_le_mul_right _ hl
  calc
    _ ≤ |M.det| * |θ i| := mul_le_mul_of_nonneg_left hi (abs_nonneg _)
    _ = |∑ j, (∑ a, θ a * M a j) * M.adjugate j i| := by rw [heq,abs_mul]
    _ ≤ ∑ j, |(∑ a, θ a * M a j) * M.adjugate j i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin k, u * L := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hθ j) (hA j i) (abs_nonneg _) hu
    _ = _ := by simp; field_simp

end MovingExceptions.Strips
