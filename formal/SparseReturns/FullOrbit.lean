import SparseReturns.OrbitPacking
import SparseReturns.Precision

/-!
# Full-resolution adaptive event bound

The approximation has a factor of the denominator on the left.
This costs only one label, at the price of using the full resolution.
-/

open Real MeasureTheory TwoStrips FibreEntropy

namespace SparseReturns
noncomputable section

variable {T x y : ℝ} {L d : ℕ}

def fullApproximation (T : ℝ) (L : ℕ) : Set ℝ :=
  {x | ∃ (d : ℕ) (a : ℤ), 0 < d ∧ d.Coprime 6 ∧ d.Coprime a.natAbs ∧
    4*d ≤ L ∧ (∃ N, exp T ≤ (orbit ((a:ℝ)/d) N).card) ∧
    d*|x-(a:ℝ)/d| ≤ exp (-5*exp T)}

theorem fullApproximation_measurable (T : ℝ) (L : ℕ) :
    MeasurableSet (fullApproximation T L) := by
  simp only [fullApproximation, Set.setOf_exists]
  refine MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun a => ?_
  have aux (P : Prop) (f : ℝ → Prop) (h : MeasurableSet {x | f x}) :
      MeasurableSet {x | P ∧ f x} := by
    by_cases hp : P
    · simpa only [hp, true_and] using h
    · simp [hp]
  apply aux
  apply aux
  apply aux
  apply aux
  apply aux
  have hc : Continuous (fun x : ℝ => (d:ℝ)*|x-(a:ℝ)/d|) :=
    continuous_const.mul (continuous_id.sub continuous_const).abs
  exact measurableSet_le hc.measurable measurable_const

theorem full_precision (hT : 100 ≤ T) (hd : 0 < d) (hL : 4*d ≤ L)
    (hx : d*|x-y| ≤ exp (-5*exp T)) :
    (d:ℝ) * (2*(6^(2*side T)*|x-y|)+1/L) < 1 := by
  have hz : |d*x-d*y| ≤ exp (-5*exp T) := by
    rw [← mul_sub, abs_mul, Nat.abs_cast]
    exact hx
  have he := orbit_error hT hz
  rw [← mul_sub, abs_mul, Nat.abs_cast] at he
  have hp : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hl : (d:ℝ)*(1/L) ≤ 1/4 := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hp (by norm_num), one_mul, mul_comm]
    exact_mod_cast hL
  have hb : exp (-(T/2)) ≤ 1/4 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (le_trans (by linarith) (Real.add_one_le_exp _))
  linarith [he.trans hb]

theorem full_count (hT : 100 ≤ T) {N : ℕ}
    (h : exp T ≤ (N:ℝ)) :
    4 * exp (T - log 8) ≤ (min (side T) N : ℕ) := by
  have hi : exp T < (side T:ℝ)+1 := Nat.lt_floor_add_one _
  have hm : 1 ≤ (side T:ℝ) := by exact_mod_cast side_pos hT
  rw [exp_sub, exp_log (by norm_num), Nat.cast_min]
  exact le_min (by linarith) (by linarith)

theorem full_approximation {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h₂ : Invariant μ 2) (h₃ : Invariant μ 3)
    (hT : 100 ≤ T) (hL : 0 < L) :
    μ.real (fullApproximation T L) * (T - log 8) ≤ gridEntropy μ L := by
  apply orbit_window h₂ h₃ (side_pos hT) hL (fullApproximation_measurable T L)
  rintro x ⟨m,a,hm,hc,_,hb,⟨N,hN⟩,hx⟩
  have hy : IntegralReal ((m:ℝ)*((a:ℝ)/m)) :=
    ⟨a, by have hp : 0 < (m:ℝ) := by positivity
           field_simp⟩
  exact ⟨m,(a:ℝ)/m,N,hm,hc,hy,full_precision hT hm hb hx,full_count hT hN⟩

end
end SparseReturns
