import ReturnEntropy.Phase
import ReturnEntropy.Scale

/-! Reduction from near-maximal Fourier coefficients to rational support.
The concentration inequality is an explicit analytic hypothesis. -/
noncomputable section
namespace ReturnEntropy

open MeasureTheory Filter Real

def Concentration (μ : Measure UnitAddCircle) (σ C : ℝ) : Prop :=
  ∀ (l : ℕ) (n : ℝ), 1 ≤ n →
    μ.real {x | exp (-n) ≤ ‖l • x‖} ≤
      C * n ^ σ * (∫ x, ‖l • x‖ ^ 2 ∂μ)

variable {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
  {p : ℕ} {σ C : ℝ}

theorem fourier_mass (pos : 1 ≤ p)
    (hp : MeasurePreserving (fun x : UnitAddCircle => p • x) μ μ)
    (k : ℕ) :
    (∫ x, ‖((p-1)*k) • x‖ ^ 2 ∂μ) ≤ (1 - ‖coefficient μ k‖) / 2 := by
  have h := phase_concentration μ pos hp k
  nlinarith [sq_nonneg (1 - ‖coefficient μ k‖)]

theorem coefficient_tail (pos : 1 ≤ p)
    (hp : MeasurePreserving (fun x : UnitAddCircle => p • x) μ μ)
    (conc : Concentration μ σ C) (hc : 0 ≤ C) (k : ℕ) (n : ℝ) (hn : 1 ≤ n) :
    μ.real {x | exp (-n) ≤ ‖((p-1)*k) • x‖} ≤
      C / 2 * n ^ σ * (1 - ‖coefficient μ k‖) := by
  refine (conc ((p-1)*k) n hn).trans ?_
  have hn' : 0 ≤ n := by linarith
  convert mul_le_mul_of_nonneg_left (fourier_mass pos hp k)
    (by positivity : 0 ≤ C * n ^ σ) using 1
  ring

theorem weighted_fourier (pos : 2 ≤ p)
    (hp : MeasurePreserving (fun x : UnitAddCircle => p • x) μ μ)
    (conc : Concentration μ σ C) (hc : 0 ≤ C)
    {u : ℕ → ℝ} {k : ℕ → ℕ} (hu : Monotone u)
    (large : ∀ j, 1 ≤ u j) (grow : Tendsto u atTop atTop)
    (hk : ∀ j, 0 < k j) (size : ∀ j, (↑((p-1)*k j) : ℝ) ≤ exp (u j))
    (cost : Summable fun j => (u (j+1) + 1)^σ * (1 - ‖coefficient μ (k j)‖)) :
    ∀ᵐ x ∂μ, x ∈ rationalPoints :=
  weighted_return (k := fun j => (p-1)*k j) (fun j => Nat.mul_pos (by omega) (hk j))
    hu large grow size (fun j => coefficient_tail (by omega) hp conc hc (k j)) cost

theorem summable_windows {u loss : ℕ → ℝ} {A D a : ℝ}
    (ha : σ < a) (hs : 0 ≤ σ) (hA : 0 ≤ A)
    (hu : ∀ j, 0 ≤ u (j+1) + 1)
    (size : ∀ j, u (j+1) + 1 ≤ A * (2 : ℝ)^j)
    (pos : ∀ j, 0 ≤ loss j)
    (cost : ∀ j, loss j ≤ D * ((2 : ℝ)^(-a))^j) :
    Summable (fun j => (u (j+1) + 1)^σ * loss j) := by
  have hge : (2 : ℝ)^(σ + -a) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsum := (summable_geometric_of_lt_one (by positivity) hge).mul_left (A^σ * D)
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (rpow_nonneg (hu i) _) (pos i))
    (fun i => ?_) hsum
  refine (mul_le_mul (rpow_le_rpow (hu i) (size i) hs)
    (cost i) (pos i) (by positivity)).trans ?_
  rw [Real.mul_rpow hA (by positivity), ← Real.rpow_natCast_mul (by norm_num),
    mul_comm (i : ℝ) σ, Real.rpow_mul_natCast (by norm_num),
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_pow]
  exact le_of_eq (by ring)

theorem coefficient_le (k : ℕ) : ‖coefficient μ k‖ ≤ 1 := by
  have h := norm_integral_le_integral_norm (μ := μ)
    (fun x : UnitAddCircle => phase (k • x))
  simpa [coefficient, phase_norm] using h

end ReturnEntropy
