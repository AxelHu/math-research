import DependentRotations.WeakCenter

/-!
# Averaging at a uniformly chosen cut

The parameter i in range N stands for a prefix of i+1 blocks. The last
cut uses the operator for zero remaining blocks, so N = 1 is included.
-/

noncomputable section
namespace DependentRotations.Mixing
open Finset MeasureTheory

variable {N : ℕ}

/-- The mean of the square roots is at most the quadratic mean. -/
theorem mean_roots (hN : 0 < N) (e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i) :
    (∑ i ∈ range N, Real.sqrt (e i)) / N ≤
      Real.sqrt ((∑ i ∈ range N, e i) / N) := by
  have hc : (∑ i ∈ range N, Real.sqrt (e i)) ≤
      Real.sqrt (∑ i ∈ range N, e i) * Real.sqrt N := by
    simpa using Real.sum_sqrt_mul_sqrt_le (range N) he (fun _ => zero_le_one)
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  rw [Real.sqrt_div' _ hn.le, div_le_div_iff₀ hn (Real.sqrt_pos_of_pos hn)]
  refine (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)).trans_eq ?_
  rw [mul_assoc, ← sq, Real.sq_sqrt hn.le]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def average (N : ℕ) (f : ℕ → E) : E :=
  (N:ℝ)⁻¹ • ∑ i ∈ range N, f i

theorem average_bound (hN : 0 < N) {e : ℕ → ℝ} (he : ∀ i, 0 ≤ e i)
    {a b : ℝ} (ha : 0 ≤ a) (f : ℕ → E)
    (hf : ∀ i < N, ‖f i‖ ≤ a * Real.sqrt (e i) + b) :
    ‖average N f‖ ≤ a * Real.sqrt ((∑ i ∈ range N, e i) / N) + b := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hsum : ‖∑ i ∈ range N, f i‖ ≤ ∑ i ∈ range N, (a * Real.sqrt (e i) + b) :=
    (norm_sum_le _ _).trans (sum_le_sum fun i hi => hf i (mem_range.mp hi))
  rw [average, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
  refine (mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hn).le).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    mul_add, ← mul_assoc _ (N:ℝ) b, inv_mul_cancel₀ hn.ne', one_mul]
  refine add_le_add_left ?_ _
  rw [mul_left_comm, ← div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (mean_roots hN e he) ha

/-- A cut averaged against its two original marginal operators. -/
def cutMean (N : ℕ) (A : ℕ → E → E) (x : E) : E :=
  average N fun i => A (N - (i+1)) (A (i+1) x)

variable {U G : Type*} [Fintype U] [MeasurableSpace G]
  {μ : Measure G} [IsProbabilityMeasure μ] [CompleteSpace E]
  {T : U → E ≃ₗᵢ[ℝ] E} {R : G → E → E} {d : G → G → ℝ}
  {p : U → ℝ} {M : ℕ} {δ c L : ℝ}

def meanCost (T : U → E ≃ₗᵢ[ℝ] E) (p : U → ℝ) (N : ℕ) (A : ℕ → E → E) (x : E) : ℝ :=
  (∑ i ∈ range N, cost T p (A (i+1) x) (A i x)) / N

theorem RatioNet.cut_bound (hn : RatioNet T R d M δ) (hc : 0 < c)
    (hp : ∀ u, c ≤ p u) (hN : 0 < N) {A : ℕ → E → E}
    (hA : ∀ j < N, ∀ y, ‖A j y‖ ≤ ‖y‖) {x : E}
    (horb : ∀ i < N, CenteredOrbit μ R d (A (i+1) x) L) (hL : 0 ≤ L) :
    ‖cutMean N A x‖ ≤ 2 * (M:ℝ) / Real.sqrt c * Real.sqrt (meanCost T p N A x)
      + δ * L := by
  refine average_bound hN
    (fun i => cost_nonneg T (fun u => hc.le.trans (hp u)) (A (i+1) x) (A i x))
    (by positivity) _ ?_
  intro i hi
  exact (hA (N - (i+1)) (by omega) _).trans (hn.center_bound hc hp (horb i hi) hL _)

end DependentRotations.Mixing
