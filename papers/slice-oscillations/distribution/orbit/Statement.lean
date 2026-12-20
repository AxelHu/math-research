import SliceOscillations.Orbit

/-! Observed count statements. Singular quotients at the exact zero phase
use the value zero. Neighbourhoods need no additional measurability hypothesis. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Orbit.Statement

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

def cov (z : Torus) :=
  mean (fun x => (width x - mean width) * (width (x+z) - mean width))

def coeff (j : ℤ) := fourierCoeff (fun x => (width x : ℂ)) j

def centered (j : ℤ) := fourierCoeff (fun x => ((width x - mean width : ℝ) : ℂ)) j

def freq (j : ℤ) := j • Rotation.shift

def weight (j : ℤ) := ‖centered j‖^2

def ρ : Measure Torus := Measure.sum (fun j =>
  ENNReal.ofReal (weight j) • Measure.dirac (freq j))

def amp (U : Set Torus) := {j : ℤ | freq j ∈ U}.indicator
  (fun j => Real.sqrt (ρ.real {freq j}))

def loss (U : Set Torus) (z : Torus) :=
  ∑' j : ℤ, amp U j ^ 2 * (1 - Real.cos (|(j:ℝ)| * ‖z‖))


def average (a : ℕ → ℝ) (n : ℕ) := (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, a i

def observed (v : Circle) (a : ℕ → ℝ) {d : ℕ} (φ : Circle × (Fin d → ℝ) → ℝ)
    (l : Fin d → ℕ) (s : ℕ) :=
  average (fun i => φ (v * spin (i+s),fun j => a (i+s+l j)))

def predicted {d : ℕ} (φ : Circle × (Fin d → ℝ) → ℝ) (l : Fin d → ℕ) :=
  mean (fun x => φ (e x,fun j => volume.real (N (e x * spin (l j)))))

def energy (a : ℕ → ℝ) (s k n : ℕ) :=
  average (fun i => (a (i+s+k) - a (i+s))^2) n / 2

def statistic (a : ℕ → ℝ) (V : Set Torus) (n s r : ℕ) :=
  average (fun j => V.indicator
    (fun x => Real.sqrt (energy a s (r+j) n / ‖x‖) / ‖x‖) ((r+j) • Rotation.shift))

theorem windows : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let v := Circle.exp θ
    0 < ((sigma v).rnDeriv volume y).toReal ∧
    ∀ (d : ℕ) (φ : Circle × (Fin d → ℝ) → ℝ), Continuous φ →
      ∀ (A : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ (l : Fin d → ℕ) (s : ℕ),
        (∀ j, s+l j ≤ A*n) → |observed v (obs v y) φ l s n - predicted φ l| < ε := by
  filter_upwards [Main.all] with θ h
  exact h.mono fun _ t => ⟨t.1,t.2.growing⟩

theorem pairs : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let a := obs (Circle.exp θ) y
    ∀ (A : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ s k : ℕ, s+k ≤ A*n →
      |average (fun i => (a (i+s)-mean width) * (a (i+s+k)-mean width)) n -
        cov (k • Rotation.shift)| < ε ∧
      |energy a s k n - (cov 0 - cov (k • Rotation.shift))| < ε := by
  filter_upwards [Main.all] with θ h
  filter_upwards [h] with y t a A ε p
  filter_upwards [t.2.covariance A ε p,t.2.energy A ε p] with n u v s k b
  have z := v s k b
  rw [Spectrum.Loss.total] at z
  exact ⟨u s k b,z⟩

theorem spectral {z : Torus} (p : z ∈ ρ.support) {U : Set Torus} (u : U ∈ 𝓝 z)
    {V : Set Torus} (v : V ∈ 𝓝 (0:Torus)) (K : ℝ) :
    ∀ᶠ m in atTop, ∀ x : Torus,
      K < average (fun j => V.indicator (fun t => Real.sqrt (loss U t / ‖t‖) / ‖t‖)
        (x+j • Rotation.shift)) m :=
  LocalOrbit.divergence (Spectrum.PerfectSupport.local_divergence p u) v K

theorem unfiltered : Tendsto (average (fun k : ℕ =>
    Real.sqrt ((cov 0 - cov (k • Rotation.shift)) / ‖k • Rotation.shift‖) /
      ‖k • Rotation.shift‖)) atTop atTop := LocalOrbit.lags

theorem moving_blocks : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let a := obs (Circle.exp θ) y
    ∀ V ∈ 𝓝 (0:Torus), ∀ (A : ℕ) (K : ℝ), ∃ N M : ℕ,
      ∀ n ≥ N, ∀ m ≥ M, ∀ s r : ℕ, s+r+m ≤ A*n → K < statistic a V n s r m := by
  filter_upwards [Main.all] with θ h
  exact h.mono fun _ t => t.2.blocks

theorem diagonal : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let a := obs (Circle.exp θ) y
    ∀ V ∈ 𝓝 (0:Torus), Tendsto (fun n => statistic a V n 0 0 n) atTop atTop := by
  filter_upwards [Main.all] with θ h
  exact h.mono fun _ t => t.2.initial

theorem near_zero : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let v := Circle.exp θ
    let a := obs v y
    ∀ (d : ℕ) (l : Fin d → ℕ) (u : Circle) (ε : ℝ), 0 < ε →
      ∃ c : ℝ, 0 < c ∧ ∀ A : ℕ, ∀ᶠ n in atTop, ∀ s ≤ A*n,
        c < average (fun i => {k : ℕ | dist (v * spin k) u < ε ∧
          ∀ j, |a (k+l j)| < ε}.indicator (fun _ => (1:ℝ)) (i+s)) n := by
  filter_upwards [Main.all] with θ h
  exact h.mono fun _ t _ l u _ p => FrequentRuns.density t.2.growing l u p

theorem first_run : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let v := Circle.exp θ
    let a := obs v y
    ∀ δ : ℝ, 0 < δ → δ < mean width → ∀ u : Circle,
      ∃ r : ℕ → ℕ, (∀ n, dist (v * spin (r n)) u < δ ∧ ∀ j < n, |a (r n+j)| < δ) ∧
        (∀ n s, dist (v * spin s) u < δ → (∀ j < n, |a (s+j)| < δ) → r n ≤ s) ∧
        (∀ A : ℕ, ∀ᶠ n in atTop, A*n < r n) := by
  filter_upwards [Main.all] with θ h
  exact h.mono fun _ t _ p q u => Escape.first t.2.growing p q u

theorem abstract_record {a : ℕ → ℝ} {v : Circle} {M : ℝ} (h : ∀ n, a n ∈ Icc 0 M)
    (law : Distribution.WindowLaw.Law v a) : Main.Record v a :=
  Main.from_joint h law

#print axioms windows
#print axioms pairs
#print axioms spectral
#print axioms unfiltered
#print axioms moving_blocks
#print axioms diagonal
#print axioms near_zero
#print axioms first_run
#print axioms abstract_record

end SliceOscillations.Orbit.Statement
