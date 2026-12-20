import SliceOscillations.Distribution

/-! Reader statements in terms of the actual counts, projection
lengths and angular integrals. Each offset quantifier uses Lebesgue
measure restricted to the projected attractor. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.Statement

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

def obs (v : Circle) (y : ℝ) (n : ℕ) :=
  (125/169:ℝ)^n * GPBranchCount.count v y univ n /
    ((sigma v).rnDeriv volume y).toReal

def width (x : Torus) := volume.real (N (e x))

def mean (g : Torus → ℝ) :=
  (∫ x, g x) / (volume : Measure Torus).real univ

def cap := essSup width volume

def cov (z : Torus) :=
  mean (fun x => (width x - mean width) * (width (x+z) - mean width))

def lag (k : ℕ) := cov (k • Rotation.shift)

def law : Measure ℝ := ((volume : Measure Torus) univ)⁻¹ • volume.map width

def empirical (a : ℕ → ℝ) (m : ℕ) : Measure ℝ :=
  (↑(m+1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (m+1), Measure.dirac (a i)

def average (a : ℕ → ℝ) (m : ℕ) := (m:ℝ)⁻¹ * ∑ i ∈ Finset.range m, a i

def frequent (P : ℕ → Prop) := ∃ M : ℕ, ∀ j : ℕ, ∃ k, j ≤ k ∧ k ≤ j+M ∧ P k

theorem scalar : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let v := Circle.exp θ
    0 < ((sigma v).rnDeriv volume y).toReal ∧
    ∀ φ : ℝ → ℝ, Continuous φ →
      Tendsto (average (fun n => φ (obs v y n))) atTop (𝓝 (∫ t, φ t ∂law)) := by
  filter_upwards [Main.all] with θ h
  exact h.mono fun _ r => ⟨r.positive,r.scalar.tests⟩

theorem finite_windows : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let v := Circle.exp θ
    ∀ (d : ℕ) (l : Fin d → ℕ) (φ : Circle × (Fin d → ℝ) → ℝ), Continuous φ →
      Tendsto (average (fun n => φ (v * spin n,fun i => obs v y (n+l i)))) atTop
        (𝓝 (mean (fun x => φ (e x,fun i => volume.real (N (e x * spin (l i))))))) := by
  filter_upwards [Main.all] with θ h
  exact h.mono fun _ r => r.joint

theorem moments : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let a := obs (Circle.exp θ) y
    (∀ k : ℕ, Tendsto (average (fun n => a n ^ k)) atTop (𝓝 (∫ t, t^k ∂law))) ∧
    (∀ U : Set ℝ, ∀ [DecidablePred (· ∈ U)], law (frontier U) = 0 →
      Tendsto (fun n : ℕ => (((Finset.range (n+1)).filter fun k => a k ∈ U).card : ℝ)
        / (↑(n+1 : ℕ) : ℝ)) atTop (𝓝 (law.real U))) ∧
    (∀ b : ℝ, cap < b → limsup (fun n => empirical a n (Ici b)) atTop = 0) := by
  filter_upwards [Main.all] with θ h
  exact h.mono fun _ r => ⟨r.scalar.moments,r.scalar.continuity,r.scalar.overshoot⟩

theorem support : law {0} = 0 ∧ 0 ∈ law.support ∧ cap ∈ law.support ∧
    law.support ⊆ Icc 0 cap ∧
    ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)), ∀ t : ℝ, t ∈ law.support ↔
      ∀ δ : ℝ, 0 < δ →
        0 < liminf (fun n => empirical (obs (Circle.exp θ) y) n (ball t δ)) atTop := by
  refine ⟨LengthLaw.no_atom,LengthLaw.support,Endpoints.upper,Endpoints.subset,?_⟩
  filter_upwards [Main.all] with θ h
  exact h.mono fun _ r => r.scalar.support

theorem endpoints : ∃ C : ℝ≥0∞, 0 < C ∧ C ≤ 50 ∧
    0 < mean width ∧ mean width < cap ∧ cap ≤ C.toReal ∧
    ∀ᵐ θ : ℝ, CommonLaw.Typical (Circle.exp θ) C ∧
      limsup (fun n => volume (N (Circle.exp θ * spin n))) atTop = ENNReal.ofReal cap := by
  obtain ⟨C,p,b,q,u,v,h⟩ := Main.constants
  exact ⟨C,p,b,q,u,v,h.mono fun _ r => ⟨r.1,r.2.1⟩⟩

theorem correlations : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let a := obs (Circle.exp θ) y
    (∀ k, Tendsto (average (fun n =>
      (a n - mean width) * (a (n+k) - mean width))) atTop (𝓝 (lag k))) ∧
    (∀ k, Tendsto (average (fun n => (a (n+k) - a n)^2)) atTop (𝓝 (2 * (cov 0 - lag k)))) ∧
    (∀ ε : ℝ, 0 < ε → frequent (fun k => ∃ r : ℝ, r < ε ∧
      Tendsto (average (fun n => (a (n+k) - a n)^2)) atTop (𝓝 r))) := by
  filter_upwards [Main.all] with θ h
  exact h.mono fun _ r => ⟨r.covariance,r.increments,r.returns⟩

theorem rigidity : Continuous cov ∧ 0 < cov 0 ∧
    (∀ k : ℕ, 0 < k → |lag k| < cov 0) ∧
    (∀ k : ℕ, 0 < k → ¬ Function.Periodic lag k) ∧
    (∀ ε : ℝ, 0 < ε → frequent (fun k => ∀ j, |lag (j+k) - lag j| < ε)) ∧
    Tendsto (average lag) atTop (𝓝 0) :=
  ⟨Correlation.continuous,Correlation.positive,fun _ => Rigidity.strict,
    fun _ => LagRange.aperiodic,fun _ => Syndetic.almost_periods,LagLaw.mean⟩

theorem lag_interval : ∃ b : ℝ, -cov 0 ≤ b ∧ b < 0 ∧ 0 < cov 0 ∧
    closure (range lag) = Icc b (cov 0) ∧
    (((volume : Measure Torus) univ)⁻¹ • volume.map cov).support = Icc b (cov 0) ∧
    ∀ t ∈ Icc b (cov 0), ∀ δ : ℝ, 0 < δ →
      frequent (fun k => |lag k - t| < δ) ∧
      0 < liminf (fun n => empirical lag n (ball t δ)) atTop :=
  Main.lag_interval

theorem lag_measure :
    Tendsto (Frequencies.series lag) atTop (𝓝 LagLaw.law) ∧
    (LagLaw.law : Measure ℝ) = ((volume : Measure Torus) univ)⁻¹ • volume.map cov :=
  ⟨LagLaw.weak,rfl⟩

#print axioms scalar
#print axioms finite_windows
#print axioms moments
#print axioms support
#print axioms endpoints
#print axioms correlations
#print axioms rigidity
#print axioms lag_interval
#print axioms lag_measure

end SliceOscillations.Distribution.Statement
