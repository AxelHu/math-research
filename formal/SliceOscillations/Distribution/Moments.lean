import SliceOscillations.Distribution.Endpoints
import SliceOscillations.Distribution.CountLaw
import SliceOscillations.Distribution.Clusters

/-! All moments and all continuity sets on one full set of offsets.
Zero is seen at every scale with positive lower frequency, while a
fixed overshoot above the essential supremum has frequency zero. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.Moments

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Angles Statistics LengthLaw CountLaw Frequencies Averages.Maximal

def limitLaw : ProbabilityMeasure ℝ := ⟨prob,inferInstance⟩

theorem variance : 0 < value (fun t => (t - value id)^2) := by
  let g := fun x : Torus => (phase x - value id)^2
  have nonneg : 0 ≤ g := fun _ => sq_nonneg _
  let f : C(Angles.Range,ℝ) :=
    ⟨fun t => ((t : ℝ) - value id)^2,by fun_prop⟩
  have ig : Integrable g volume := Empirical.integrable_test observable f
  change 0 < (∫ x : Torus, g x) / (volume : Measure Torus).real univ
  apply div_pos _ measureReal_univ_pos
  refine (integral_nonneg nonneg).lt_of_ne ?_
  intro e
  have z := (integral_eq_zero_iff_of_nonneg nonneg ig).mp e.symm
  apply (short Statistics.pos).ne'
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [z] with x hx h
  exact (sq_pos_of_ne_zero (sub_ne_zero.mpr (show phase x < value id from h).ne)).ne' hx

theorem weak {v : Circle} {y : ℝ} (h : law v y) :
    Tendsto (series (sample v y)) atTop (𝓝 limitLaw) := by
  apply Frequencies.weak
  intro φ c
  change Tendsto _ _ (𝓝 (∫ x, φ x ∂prob))
  rw [LengthLaw.integral c]
  exact h φ c

structure Record (a : ℕ → ℝ) : Prop where
  tests : ∀ φ : ℝ → ℝ, Continuous φ →
    Tendsto (avg (fun n => φ (a n))) atTop (𝓝 (∫ x, φ x ∂prob))
  moments : ∀ k : ℕ, Tendsto (avg (fun n => a n ^ k)) atTop (𝓝 (∫ x, x^k ∂prob))
  weak_limit : Tendsto (series a) atTop (𝓝 limitLaw)
  continuity : ∀ U : Set ℝ, ∀ [DecidablePred (· ∈ U)], prob (frontier U) = 0 →
    Tendsto (fun n : ℕ => (((Finset.range (n+1)).filter fun k => a k ∈ U).card : ℝ)
      / (↑(n+1 : ℕ) : ℝ)) atTop (𝓝 (prob.real U))
  zero : ∀ δ : ℝ, 0 < δ → 0 < Clusters.lower a (ball 0 δ)
  peak : ∀ δ : ℝ, 0 < δ → 0 < Clusters.lower a (ball topLength δ)
  overshoot : ∀ b : ℝ, topLength < b → Clusters.upper a (Ici b) = 0
  support : ∀ t : ℝ, t ∈ prob.support ↔ ∀ δ : ℝ, 0 < δ → 0 < Clusters.lower a (ball t δ)

theorem record {v : Circle} {y : ℝ} (h : law v y) : Record (sample v y) := by
  have w := weak h
  have tests : ∀ φ : ℝ → ℝ, Continuous φ →
      Tendsto (avg (fun n => φ (sample v y n))) atTop (𝓝 (∫ x, φ x ∂prob)) := by
    intro φ c
    rw [LengthLaw.integral c]
    exact h φ c
  exact ⟨tests,fun k => tests (fun x => x^k) (by fun_prop),w,
    fun _ _ c => sets w c,fun _ p => Clusters.visits w LengthLaw.support p,
    fun _ p => Clusters.visits w Endpoints.upper p,
    fun _ b => Clusters.rare w isClosed_Ici (Endpoints.tails b),
    fun t => (Clusters.characterize w t).1⟩

theorem all : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    0 < Averages.Offsets.density (Circle.exp θ) y ∧ Record (sample (Circle.exp θ) y) := by
  filter_upwards [CountLaw.all] with θ h
  exact h.mono fun _ a => ⟨a.1,record a.2⟩

end SliceOscillations.Distribution.Moments
