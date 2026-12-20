import DistinctPressure.DirectRecognition
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.Ring

/-! Transfer independence from normalized frames to the original charts.
The binomial expansion gives a span inclusion, which suffices because both
indexed families have the same size. -/

noncomputable section

open Set Module

namespace DistinctPressure

variable {K : Set ℝ} {I : Type*} {n : ℕ}

/-- Affine postcomposition may vary from one chart to the next. -/
def normalizedField (a : I → MarkerChart K) (α β : I → ℝ)
    (z : I × Fin (n+1)) (x : K) : ℝ :=
  (α z.1 * (a z.1).C x + β z.1) ^ z.2.val / (α z.1 * deriv (a z.1).C x)

theorem normalizedField_span_le (a : I → MarkerChart K) (α β : I → ℝ) (n : ℕ) :
    Submodule.span ℝ (range (normalizedField (n := n) a α β)) ≤
      Submodule.span ℝ (range (markerField a (@Fin.val (n+1)))) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i, j⟩, rfl⟩
  let c := fun m => (α i ^ m * β i ^ (j.val - m) * ↑(j.val.choose m)) / α i
  let v := fun (m : ℕ) (x : K) => (a i).C x ^ m / deriv (a i).C x
  have he : normalizedField (n := n) a α β (i, j) =
      ∑ m ∈ Finset.range (j.val + 1), c m • v m := by
    ext x
    simp only [normalizedField, add_pow, div_eq_mul_inv, Finset.sum_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, c, v]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_pow, mul_inv]
    ring
  rw [he]
  apply Submodule.sum_mem
  intro m hm
  apply Submodule.smul_mem
  have hm' : m < n + 1 := (Finset.mem_range.mp hm).trans_le j.isLt
  exact Submodule.subset_span (mem_range_self (f := markerField a (@Fin.val (n+1))) (i, ⟨m, hm'⟩))

theorem independent_markerField_of_normalized [Fintype I] (a : I → MarkerChart K)
    (α β : I → ℝ)
    (hi : LinearIndependent ℝ (normalizedField (n := n) a α β)) :
    LinearIndependent ℝ (markerField a (@Fin.val (n+1))) := by
  apply linearIndependent_iff_card_le_finrank_span.mpr
  letI := FiniteDimensional.span_of_finite ℝ (finite_range (markerField a (@Fin.val (n+1))))
  exact (linearIndependent_iff_card_le_finrank_span.mp hi).trans
    (Submodule.finrank_mono (normalizedField_span_le a α β n))

end DistinctPressure
