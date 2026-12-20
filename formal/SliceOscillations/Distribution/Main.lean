import SliceOscillations.Distribution.Pairs
import SliceOscillations.Distribution.Peak
import SliceOscillations.Distribution.LagLaw

/-! One full set simultaneously handles arbitrary continuous tests,
every finite tuple of lags, and all positive-lag covariance and
mean-square laws. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.Main

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Angles CountLaw Correlation Syndetic Pairs Averages.Maximal

structure AtObservation (v : Circle) (y : ℝ) : Prop where
  positive : 0 < Averages.Offsets.density v y
  scalar : Moments.Record (sample v y)
  joint : WindowLaw.Law v (sample v y)
  covariance : ∀ k, Tendsto (avg (centeredPair (sample v y) k)) atTop (𝓝 (lag k))
  increments : ∀ k, Tendsto (avg (squaredGap (sample v y) k)) atTop (𝓝 (2 * (cov 0 - lag k)))
  returns : ∀ ε : ℝ, 0 < ε → BoundedGaps (fun k => ∃ r : ℝ, r < ε ∧
    Tendsto (avg (squaredGap (sample v y) k)) atTop (𝓝 r))

theorem all : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    AtObservation (Circle.exp θ) y := by
  filter_upwards [Moments.all,Process.all] with θ a b
  filter_upwards [a,b] with y u v
  exact ⟨u.1,u.2,v.2,covariances v.2,Pairs.increments v.2,fun _ => nearly_repeats v.2⟩

theorem constants :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≤ 50 ∧
      0 < Angles.value id ∧ Angles.value id < Statistics.topLength ∧
      Statistics.topLength ≤ C.toReal ∧
      ∀ᵐ θ : ℝ, let v := Circle.exp θ
        CommonLaw.Typical v C ∧ peak v = ENNReal.ofReal Statistics.topLength ∧
        ∀ᵐ y ∂volume.restrict (N v), AtObservation v y := by
  obtain ⟨C,p,b,h⟩ := CommonLaw.typical
  exact ⟨C,p,b,Statistics.pos,Statistics.strict,
    Statistics.common (ne_top_of_le_ne_top (by norm_num) b) h,h.and (Peak.equality.and all)⟩

theorem lag_interval :
    ∃ b : ℝ, -cov 0 ≤ b ∧ b < 0 ∧ 0 < cov 0 ∧
      closure (range lag) = Icc b (cov 0) ∧
      LagLaw.prob.support = Icc b (cov 0) ∧
      ∀ t ∈ Icc b (cov 0), ∀ δ : ℝ, 0 < δ →
        BoundedGaps (fun k => |lag k - t| < δ) ∧ 0 < Clusters.lower lag (ball t δ) := by
  obtain ⟨b,l,p,e⟩ := LagRange.interval
  refine ⟨b,l,p,Correlation.positive,LagRange.closure_lag.trans e,LagLaw.support.trans e,?_⟩
  intro t h δ d
  rw [← e] at h
  have mem : t ∈ LagLaw.prob.support := by rwa [LagLaw.support]
  exact ⟨LagRange.often h d,Clusters.visits LagLaw.weak mem d⟩

end SliceOscillations.Distribution.Main
