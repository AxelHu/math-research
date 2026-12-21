import CutOverlaps.SegmentDifferences

/-! Lower bound on a segment of fixed length. The factorial in
the forward difference cancels the small spacing of the grid. -/

noncomputable section
open Set Polynomial
namespace CutOverlaps.Segment

variable {u δ M : ℝ} {m : ℕ}

def cost (δ : ℝ) := 2 / δ * Real.exp 1

theorem cost_ge (pos : 0 < δ) (small : δ ≤ 1) : 1 ≤ cost δ := by
  apply one_le_mul_of_one_le_of_one_le
  · exact (one_le_div pos).mpr (by linarith only [small])
  exact Real.one_le_exp (by norm_num)

theorem sample_price (pos : 0 < δ) (small : δ ≤ 1) (nonneg : 0 ≤ M)
    (bound : (δ / ((m:ℝ)+1))^m * (m.factorial:ℝ) ≤ (2:ℝ)^m * M) :
    1 ≤ cost δ ^ (m+1) * M := by
  have exp : ((m:ℝ)+1)^m / (m.factorial:ℝ) ≤ Real.exp 1 ^ (m+1) := by
    have h := Real.pow_div_factorial_le_exp ((m:ℝ)+1) (by positivity) m
    rw [←Real.exp_nat_mul, mul_one, Nat.cast_add, Nat.cast_one]
    exact h
  have fact : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  calc
    (1:ℝ) = ((δ/((m:ℝ)+1))^m * (m.factorial:ℝ)) *
        ((((m:ℝ)+1)^m / (m.factorial:ℝ)) * (1/δ)^m) := by
      rw [div_pow,div_pow,one_pow]
      field_simp
    _ ≤ ((2:ℝ)^m * M) * (Real.exp 1^(m+1) * (1/δ)^m) := by
      exact mul_le_mul bound (mul_le_mul_of_nonneg_right exp (by positivity))
        (by positivity) (by positivity)
    _ = (2/δ)^m * Real.exp 1^(m+1) * M := by
      rw [div_pow,div_pow,one_pow]
      ring
    _ ≤ _ := by
      rw [cost,mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ ((one_le_div pos).mpr (by linarith only [small])) (Nat.le_succ m))
        (by positivity)) nonneg

theorem sample {p : ℂ[X]} (monic : p.Monic) (u : ℝ)
    (pos : 0 < δ) (small : δ ≤ 1) :
    ∃ t ∈ Icc u (u+δ), 1 ≤ cost δ ^ (p.natDegree+1) * ‖p.eval (t:ℂ)‖ := by
  let d := δ / ((p.natDegree:ℝ)+1)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨i,hi,bound⟩ := spaced_sample p monic u d hd
  have le : d*i ≤ δ := by
    calc
      _ ≤ d*((p.natDegree:ℝ)+1) :=
        mul_le_mul_of_nonneg_left ((show (i:ℝ) ≤ p.natDegree by exact_mod_cast hi).trans
          (le_add_of_nonneg_right zero_le_one)) hd.le
      _ = _ := div_mul_cancel₀ _ (by positivity)
  exact ⟨u+d*i,⟨le_add_of_nonneg_right (by positivity),add_le_add_right le u⟩,
    sample_price pos small (norm_nonneg _) bound⟩

end CutOverlaps.Segment
