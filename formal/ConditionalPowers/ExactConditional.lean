import ConditionalPowers.RestrictionSlope
import ConditionalPowers.CoveredSlope

/-! Join the two local-dimension arguments for an actual finite
conditional measure. The fibre covers and the lower bounds on the
full-mass countable family of restrictions are explicit hypotheses.
This is not a construction of those conditional measures. -/

noncomputable section

open Filter Topology MeasureTheory Metric Set Real
open scoped ENNReal

namespace ConditionalPowers.ExactConditional

open FibreMeasure CoveredSlope

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [HasBesicovitchCovering X]

def epsilon (n : ℕ) : ℝ := 1/((n:ℝ)+1)

/-- The exact fibre-local-dimension conclusion from the two classes of
estimates in Section 5. The coverings may depend on the slack n. -/
theorem exact_local_from_covers_and_restrictions (ν : Measure X) [IsFiniteMeasure ν]
    {d : ℝ} (hd : 0≤d)
    (S : ℕ → Set X) (hs : ∀ n, MeasurableSet (S n))
    (cover : ∀ᵐ z ∂ν, ∃ n, z∈S n)
    (piece : ∀ n, ∀ᵐ z ∂ν.restrict (S n),
      ∀ b<d, ∀ᶠ r : ℝ in 𝓝[>] 0, b<localSlope (ν.restrict (S n)) z r)
    (upper : ∀ n : ℕ, ∃ (s : Set X) (C : ℕ → Finset X), (∀ᵐ z ∂ν, z∈s) ∧
      (∀ m, s⊆⋃ x∈C m, ball x (dyadic (m+1))) ∧
      (∑' m, ((C m).card:ℝ≥0∞)*ENNReal.ofReal (dyadic (m+1)^(d+epsilon n)))≠∞) :
    exactLocal ν d := by
  have L := RestrictionSlope.ae_lower_slope_of_countable_restrictions ν S hs cover d piece
  have U : ∀ᵐ z ∂ν, ∀ n : ℕ, ∀ b>d+epsilon n, ∀ᶠ r : ℝ in 𝓝[>] 0, localSlope ν z r<b := by
    rw [ae_all_iff]
    intro n
    obtain ⟨s,C,hfull,hcov,hfin⟩ := upper n
    have hd' : 0≤d+epsilon n := add_nonneg hd (by unfold epsilon; positivity)
    exact ae_upper_slope_from_dyadic_covers ν hd' s hfull C hcov hfin
  filter_upwards [L,U] with z hlow hupp
  apply tendsto_order.2
  refine ⟨hlow,?_⟩
  intro b hb
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0<b-d by linarith)
  have hh : d+epsilon n < b := by unfold epsilon; linarith
  exact hupp n b hh

end ConditionalPowers.ExactConditional
