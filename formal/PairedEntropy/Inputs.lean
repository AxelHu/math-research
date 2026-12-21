import PairedEntropy.Band
import PairedEntropy.Choices

/-! Unroll the parameter-free input fields for a given frequency. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


def threshold (b d : ℝ) := exp (-((d+2)*b))
def allowance (m : ℕ) (b a M : ℝ) := M*exp (-a*(m*b))

theorem threshold_ok (d b : ℝ) : exp (d*b)*threshold b d = exp (-(2*b)) := by
  rw [threshold,←exp_add]
  congr 1
  ring


variable {Ω I K F G : Type*} [Fintype Ω] [Fintype I] [Fintype K] [Fintype F] [Fintype G]
  {l m : ℕ} {n b d s q η ε A B R M a : ℝ}
  (T : Tilt Ω I (duration l m)) (Y : ℕ → ℕ → Ω → K)
  (source : Ω → F) (angle : ℕ → Ω → G) (noise : Ω → Prop)

/-- C, B and R in the informal argument are replaced here by an additive
logarithmic packing constant A, a terminal energy bound B, and a log-cost R
for the endpoint estimates. Only A needs to be fixed before b. -/
structure Inputs (n b d s q η ε A B R M a : ℝ) : Prop where
  terminal : ∀ x, T.A (duration l m) x ≤ B
  fanout : Fanout T.cell (duration l m) (exp (d*b))
  direction : Angular Y l m (d*b)
  source_ref : Refines source (T.cell 0)
  source_root : branching source (T.cell 0) (rootCost m b d R)
  pin_ref : ∀ i < l, Refines (angle i) (Y i 0)
  pin_root : ∀ i < l, branching (angle i) (Y i 0) R
  spatial : T.μ.mass (over T.μ T.E source (T.cell (duration l m))
    (spatialGain l m n b s η R)) ≤ allowance m b a M
  angular : ∀ i < l, T.μ.mass (over T.μ T.E (angle i) (Y i m)
    (angularGain m b q η)) ≤ allowance m b a M
  tail : T.μ.mass noise ≤ allowance m b a M
  counts : ∀ h : 0 < T.delta, Polar T (Plan.reversed l m) Y h noise ε (threshold b d)
    (productCost d b A)

abbrev Ready (l m : ℕ) (n b d s q η R A : ℝ) :=
  Budget l m n b d s q η R (productCost d b A)
    (spatialGain l m n b s η R) (angularGain m b q η) (rootCost m b d R) R

theorem input_tails (U : Ready l m n b d s q η R A) (hR : 0 ≤ R) (ha : 0 < a)
    (hM : 0 ≤ M) :
    Tails m b d n (spatialGain l m n b s η R) (angularGain m b q η)
      (allowance m b a M) (allowance m b a M) (allowance m b a M) a M := by
  have hs : 13*η ≤ s-1 := by linarith only [U.gap,U.direction_top]
  have hq : 13*η ≤ q := by linarith only [U.gap,U.source_top]
  have hn := U.positive
  have hb := U.clock.step
  have hη := U.eta
  have hd := U.dim
  have hw : 0 ≤ (m:ℝ)*b := by positivity
  refine ⟨ha,hM,?_,?_,?_,?_,le_rfl,le_rfl,le_rfl⟩
  · have hr : 0 ≤ rootCost m b d R := by unfold rootCost; positivity
    linarith only [U.spatial_income, hr,mul_le_mul_of_nonneg_right hs hn.le,mul_pos hη hn]
  · exact mul_nonneg (by linarith only [hq,hη]) hw
  · unfold spatialGain
    linarith only [hR,mul_le_mul_of_nonneg_right U.source_top hn.le,
      mul_le_mul_of_nonneg_left U.clock.full U.source_nonneg, hn, mul_pos hη hn]
  · exact mul_le_mul_of_nonneg_right (by linarith only [U.direction_top,hη]) hw

end PairedEntropy
