import SidonTransfer

open Filter MeasureTheory Finset
open scoped Topology ENNReal

namespace SidonTransfer.MetricTests

/-- This statement spells out the ordered integer-part count and exact main
term separately from their library definitions. The analytic input is explicit. -/
theorem metric_reduction (a : ℕ→ℤ) (ha : ∀ j, 2≤a j) (μ : Measure ℝ)
    (U : ℕ→ℝ) (C : ℕ→ℝ→ℝ)
    (hU : ∀ N, U N=∑ j ∈ range (N+1), (Real.log (a j:ℝ))⁻¹)
    (hC : ∀ N x, C N x=∑ j ∈ range (N+1), if Nat.Prime (⌊x*a j⌋).toNat then 1 else 0)
    (h : ∀ m : ℕ, ∃ k : ℕ→ℕ, StrictMono k ∧
      (∀ᶠ j in atTop, U (k (j+1))≤(1+1/(m+1:ℝ))*U (k j)) ∧
      (∑' j, ∫⁻ x, ENNReal.ofReal (|C (k j) x/U (k j)-1|^2) ∂μ)≠∞) :
    ∀ᵐ x ∂μ, Tendsto (fun n => C n x/U n) atTop (𝓝 1) := by
  have hu : U=MetricDilation.primeMass a := funext hU
  have hc : C=MetricDilation.primeCount a := funext fun N => funext (hC N)
  subst U C
  exact MetricDilation.rounded_prime_metric_from_grids μ a ha h

end SidonTransfer.MetricTests
