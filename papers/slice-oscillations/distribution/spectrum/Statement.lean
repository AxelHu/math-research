import SliceOscillations.Spectrum

/-! Standalone statements using the actual counts, Fourier coefficients,
centered atomic measure, and radial lag windows. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.Statement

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

abbrev window (r : ℕ) := Icc (Real.pi / (2 * 2^r)) ((3*Real.pi/4) / 2^r)

def regular (P : ℕ → Prop) := ∃ M : ℕ, ∀ j : ℕ, ∃ k, j ≤ k ∧ k ≤ j+M ∧ P k

def readout (v : Circle) (y : ℝ) (z : Torus) (m : ℕ) :=
  (m:ℂ)⁻¹ * ∑ n ∈ Finset.range m, (obs v y n : ℂ) * fourier (-(n:ℤ)) z

theorem observation : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let v := Circle.exp θ
    0 < ((sigma v).rnDeriv volume y).toReal ∧
    (∀ i : ℤ, Tendsto (readout v y (freq i)) atTop
      (𝓝 (fourier i (e.symm v) * coeff i))) ∧
    ∀ z : Torus, z ∉ range freq → Tendsto (readout v y z) atTop (𝓝 0) := by
  filter_upwards [Distribution.Main.all] with θ h
  filter_upwards [h] with y r
  have t := FourierBohr.from_joint r.joint
  exact ⟨r.positive,t.resonant,t.other⟩

theorem modes : Injective freq ∧ coeff 0 = (mean width : ℂ) ∧ centered 0 = 0 ∧
    (∀ i, i ≠ 0 → centered i = coeff i) ∧
    ∀ i, coeff i ≠ 0 → (4:ℤ) ∣ i :=
  ⟨Atoms.injective,Arithmetic.constant_mode,Centered.zero,fun _ p => Centered.off_zero p,
    fun _ p => QuarterTurn.restriction p⟩

theorem filters {ι : Type} [Countable ι] (z : ι → Torus) {w : ι → ℂ}
    (s : Summable fun i => ‖w i‖) {g : Torus → ℂ}
    (h : (fun x => ∑' i, w i * (width (x+z i) : ℂ)) =ᵐ[AddCircle.haarAddCircle] g)
    (c : Continuous g) : g = 0 :=
  Filters.representative z s h c

theorem local_modes {I : Type*} (z : I → Torus) {i : ℤ} (p : coeff i ≠ 0)
    {U : Set (I → Torus)} (u : U ∈ 𝓝 (i • z)) :
    ¬ Summable ({j : ℤ | j • z ∈ U}.indicator (fun j => ‖coeff j‖)) :=
  Localization.product Residual.signal p z u

theorem progressions {q : ℕ} (p : 0 < q) :
    (¬ Summable ({j : ℤ | (q:ℤ) ∣ j}.indicator (fun j => ‖coeff j‖))) ∧
    ∀ i, coeff i ≠ 0 →
      ¬ Summable ({j : ℤ | (q:ℤ) ∣ j-i}.indicator (fun j => ‖coeff j‖)) :=
  ⟨Arithmetic.multiples p,fun _ h => Arithmetic.progression p h⟩

theorem spectral_measure : ρ univ = ENNReal.ofReal (cov 0) ∧
    (∀ i : ℤ, ρ {freq i} = ENNReal.ofReal (weight i)) ∧
    (∀ k : ℤ, (∫ x, fourier k x ∂ρ) = (cov (k • Rotation.shift) : ℂ)) ∧
    HasSum weight (cov 0) ∧
    ∀ z : Torus, HasSum (fun j => (weight j : ℂ) * fourier j z) (cov z : ℂ) :=
  ⟨Atoms.total,Atoms.singleton,SpectralIdentity.all,Centered.total,Centered.expansion⟩

theorem spectrum : ρ {0} = 0 ∧ 0 ∈ ρ.support ∧ Perfect ρ.support ∧
    ∀ z ∈ ρ.support, ∀ U ∈ 𝓝 z, ¬ Summable (amp U) :=
  ⟨Atoms.no_dc,PerfectSupport.zero,PerfectSupport.perfect,
    fun _ p _ h => PerfectSupport.local_divergence p h⟩

theorem strict_interval : ∃ b : ℝ, -cov 0 < b ∧ b < 0 ∧
    closure (range (fun k : ℕ => cov (k • Rotation.shift))) = Icc b (cov 0) ∧
    Distribution.LagLaw.prob.support = Icc b (cov 0) := Strict.interval

theorem full_loss : ∀ z, loss univ z = cov 0 - cov z := Loss.total

theorem rates {z : Torus} (p : z ∈ ρ.support) {U : Set Torus} (u : U ∈ 𝓝 z) :
    Continuous (loss U) ∧
    Tendsto (fun x => loss U x / ‖x‖^2) (𝓝[≠] (0:Torus)) atTop ∧
    ∀ η : ℝ, 0 < η → ∀ K : ℝ, ∀ V ∈ 𝓝 (0:Torus),
      regular (fun k => 0 < k ∧ k • Rotation.shift ∈ V ∧
        K < loss U (k • Rotation.shift) / ‖k • Rotation.shift‖ ^ (1+η)) := by
  have h := PerfectSupport.local_divergence p u
  exact ⟨Loss.continuous _,Quadratic.all_returns h,
    fun _ e K _ v => LagWindows.often h e K v⟩

theorem annular {z : Torus} (p : z ∈ ρ.support) {U : Set Torus} (u : U ∈ 𝓝 z) :
    (∀ τ : ℕ → Torus, (∀ r, ‖τ r‖ ∈ window r) →
      ¬ Summable (fun r => Real.sqrt (2 * 2^r * loss U (τ r)))) ∧
    (∀ b : ℕ → ℝ, Summable b →
      ∃ᶠ r in atTop, ∀ x : Torus, ‖x‖ ∈ window r → b r ^ 2 < 2 * 2^r * loss U x) ∧
    (∀ η : ℝ, 0 < η → ∀ K : ℝ,
      ∃ᶠ r in atTop, ∀ x : Torus, ‖x‖ ∈ window r → K < loss U x / ‖x‖^(1+η)) ∧
    ∀ δ : ℝ, 0 < δ → ∀ K : ℝ, 0 ≤ K →
      ∃ᶠ r in atTop, ∀ x : Torus, ‖x‖ ∈ window r →
        K * ‖x‖ / ((r:ℝ)+1)^(2+δ) < loss U x := by
  have h := PerfectSupport.local_divergence p u
  exact ⟨fun _ w => ShellEnergy.divergent h w,fun _ b => Annuli.frequent h b,
    fun _ e K => PowerEnvelope.frequent h e K,fun _ e _ k => LogEnvelope.frequent h e k⟩

theorem dini {z : Torus} (p : z ∈ ρ.support) {U : Set Torus} (u : U ∈ 𝓝 z)
    {a : ℝ} (q : 0 < a) :
    ¬ IntegrableOn (fun t : ℝ => Real.sqrt (loss U (t:Torus) / t) / t) (Ioc 0 a) volume :=
  Dini.divergence (PerfectSupport.local_divergence p u) q

theorem lags (r : ℕ) :
    regular (fun k => ‖k • Rotation.shift‖ ∈ window r) ∧
    (∀ k : ℕ, ‖k • Rotation.shift‖ ∈ window r → 0 < k) ∧
    Tendsto (fun n : ℕ => (((Finset.range (n+1)).filter
      fun k => ‖k • Rotation.shift‖ ∈ window r).card : ℝ) /
        (↑(n+1 : ℕ) : ℝ)) atTop (𝓝 (1 / (4 * 2^r))) :=
  ⟨LagWindows.visits r,fun _ h => LagWindows.positive h,LagWindows.density r⟩

#print axioms observation
#print axioms modes
#print axioms filters
#print axioms local_modes
#print axioms progressions
#print axioms spectral_measure
#print axioms spectrum
#print axioms strict_interval
#print axioms full_loss
#print axioms rates
#print axioms annular
#print axioms dini
#print axioms lags

end SliceOscillations.Spectrum.Statement
