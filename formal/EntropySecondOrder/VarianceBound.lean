import EntropySecondOrder.FactorTest
import EntropySecondOrder.BaseBound
import EntropyIncrements.Variance.Power

/-!
# Second-order entropy powers for unrelated convolution decompositions

The input criterion is the variance inequality for bounded tests of
the common sum distribution, together with equality of the sum laws.
The real-valued reduction preserves each entropy appearing below.
-/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder
open EntropyIncrements EntropyIncrements.Gauss

open EntropyIncrements.Gauss.Factors

universe u v
variable {G : Type v} [AddCommGroup G] [IsAddTorsionFree G]
    {J : Type*} [Fintype J] {F : J → Factor.{u} G} {j₀ : J} {w : J → ℝ}

theorem real_factor_tests {F : J → Factor.{u} ℝ} (h : Criterion F j₀ w) :
    Tests h.data := by
  intro j
  change Estimate (F j).L ((F j₀).profile univ).M (F j₀).eta (F j).Q
  rw [← funext (h.common_M j), ← funext (h.common_eta j)]
  exact factor_estimate (F j)

/-- Spliced entropy powers, including the endpoint c = 63. -/
theorem variance_splice (h : Criterion F j₀ w) {c : ℝ} (hc : 63 ≤ c) :
    (∑ j, w j * splice c (exp (F j).L)) ≤ splice c (exp (F j₀).H) := by
  obtain ⟨φ,hφ⟩ := Factor.model F
  let K := fun j => (F j).realMap φ
  have hr : Criterion K j₀ w := h.image φ
  have hy (j : J) : (F j).H = (K j).H := hφ j univ
  have hz (j : J) : (F j).L = (K j).L := hφ j kept
  simp_rw [hy,hz]
  exact splice_power hr.data (real_factor_tests hr) hc

end EntropySecondOrder
