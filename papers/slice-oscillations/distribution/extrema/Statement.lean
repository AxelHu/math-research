import SliceOscillations.Extrema

/-! Observable finite averages, unrestricted lag tuples and all
sufficiently long lengths. Lower bounds on the starts may be chosen
after the length and the tuple. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.Statement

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

def mean (g : Torus → ℝ) := (∫ x, g x) / (volume : Measure Torus).real univ

def cov (z : Torus) :=
  mean (fun x => (width x - mean width) * (width (x+z) - mean width))

def average (a : ℕ → ℝ) (n : ℕ) := (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, a i

def scalar (a : ℕ → ℝ) (s : ℕ) := average (fun i => a (i+s))

abbrev Test (d : ℕ) := Circle × (Fin d → ℝ) → ℝ

def observed {d : ℕ} (v : Circle) (a : ℕ → ℝ) (φ : Test d) (l : Fin d → ℕ) (s : ℕ) :=
  average (fun i => φ (v * spin (i+s),fun j => a (i+s+l j)))

def angular {d : ℕ} (φ : Test d) (l : Fin d → ℕ) :=
  mean (fun x => φ (e x,fun j => volume.real (N (e x * spin (l j)))))

def silent {d : ℕ} (φ : Test d) := mean (fun x => φ (e x,0))

def total {d : ℕ} (a : ℕ → ℝ) (l : Fin d → ℕ) (s n : ℕ) :=
  ∑ j, scalar a (s+l j) n

def both (a : ℕ → ℝ) (k s n : ℕ) (c g ε : ℝ) : Prop :=
  |average (fun i => (a (i+s)-mean width) * (a (i+s+k)-mean width)) n-c| < ε ∧
    |average (fun i => (a (i+s+k)-a (i+s))^2) n-g| < ε

def threshold {d : ℕ} (t : Fin d → ℝ) : Test d :=
  {w : Circle × (Fin d → ℝ) | ∀ j, t j < w.2 j}.indicator (fun _ => (1:ℝ))

def frequency {d : ℕ} (l : Fin d → ℕ) (t : Fin d → ℝ) :=
  volume.real {x : Torus | ∀ j, t j < width (x+l j • Rotation.shift)} /
    (volume : Measure Torus).real univ

theorem means : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let a := obs (Circle.exp θ) y
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∀ s, scalar a s n < mean width + ε) ∧
      (∀ L : ℕ, ∀ z ∈ Icc 0 (mean width), ∃ s ≥ L, |scalar a s n-z| < ε) := by
  filter_upwards [Visits.Main.all] with θ h
  exact h.mono fun _ a _ p => Single.mean a.1 a.2 p

theorem windows : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let v := Circle.exp θ
    let a := obs v y
    ∀ (d : ℕ) (φ : Test d), Continuous φ →
      (∀ u : Circle, ∀ x z : Fin d → ℝ, (∀ j, 0 ≤ x j) → (∀ j, x j ≤ z j) → φ (u,x) ≤ φ (u,z)) →
      (∀ l, silent φ ≤ angular φ l) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ l : Fin d → ℕ,
        (∀ s, observed v a φ l s n ∈ Ioo (silent φ-ε) (angular φ l+ε)) ∧
        (∀ L : ℕ, ∀ z ∈ Icc (silent φ) (angular φ l),
          ∃ s ≥ L, |observed v a φ l s n-z| < ε) := by
  filter_upwards [Main.all] with θ h
  exact h.mono fun _ a => a.2.2.1

theorem errors : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let v := Circle.exp θ
    let a := obs v y
    ∀ (d : ℕ) (φ : Test d), Continuous φ → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ (l : Fin d → ℕ) (s : ℕ),
        |observed v a φ l s n - angular φ l| <
          ε + C * ((d:ℝ) * mean width - total a l s n) ∧
        |observed v a φ l s n - silent φ| < ε + C * total a l s n := by
  filter_upwards [Visits.Main.all] with θ h
  exact h.mono fun _ a _ _ c _ p => Main.deficit a.1 a.2 c p

theorem rigidity : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let v := Circle.exp θ
    let a := obs v y
    ∀ (d : ℕ) (φ : Test d), Continuous φ → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ (l : Fin d → ℕ) (s : ℕ),
        ((d:ℝ) * mean width - total a l s n < δ → |observed v a φ l s n - angular φ l| < ε) ∧
        (total a l s n < δ → |observed v a φ l s n - silent φ| < ε) := by
  filter_upwards [Visits.Main.all] with θ h
  filter_upwards [h] with y a v u d φ c ε p
  obtain ⟨δ,q,b⟩ := Rigidity.near a.1 a.2.fixed c p
  refine ⟨δ,q,?_⟩
  filter_upwards [b] with n g l s
  have t := g l s
  rw [Defect.gap,SumTest.predicted,SumTest.observed] at t
  exact t

theorem simultaneous : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let v := Circle.exp θ
    let a := obs v y
    ∀ (d r : ℕ) (F : Fin r → Test d), (∀ j, Continuous (F j)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (l : Fin d → ℕ) (L : ℕ),
        (∃ s ≥ L, ∀ j, |observed v a (F j) l s n - angular (F j) l| < ε) ∧
        (∃ s ≥ L, ∀ j, |observed v a (F j) l s n - silent (F j)| < ε) := by
  filter_upwards [Visits.Main.all] with θ h
  exact h.mono fun _ a _ _ F c _ p => Simultaneous.all a.1 a.2 F c p

theorem pairs : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let a := obs (Circle.exp θ) y
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k L : ℕ,
      (∃ s ≥ L, both a k s n (cov (k • Rotation.shift))
        (2 * (cov 0 - cov (k • Rotation.shift))) ε) ∧
      (∃ s ≥ L, both a k s n ((mean width)^2) 0 ε) := by
  filter_upwards [Visits.Main.all] with θ h
  exact h.mono fun _ a _ p => PairReadout.all a.1 a.2 p

theorem exceedances : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let v := Circle.exp θ
    let a := obs v y
    ∀ (d : ℕ) (t : Fin d → ℝ), (∀ j, ∀ᵐ x : Torus, width x ≠ t j) →
      (∃ j, 0 < t j) → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ l : Fin d → ℕ,
        (∀ s, observed v a (threshold t) l s n < frequency l t + ε) ∧
        (∀ L : ℕ, ∃ s ≥ L, observed v a (threshold t) l s n = 0) ∧
        (∀ L : ℕ, ∀ z ∈ Icc 0 (frequency l t),
          ∃ s ≥ L, |observed v a (threshold t) l s n-z| < ε) := by
  filter_upwards [Main.all] with θ h
  exact h.mono fun _ a => a.2.2.2

theorem fixed_frequency : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let v := Circle.exp θ
    let a := obs v y
    ∀ (d : ℕ) (t : Fin d → ℝ), (∀ j, ∀ᵐ x : Torus, width x ≠ t j) →
      ∀ l : Fin d → ℕ, Tendsto (observed v a (threshold t) l 0) atTop (𝓝 (frequency l t)) := by
  filter_upwards [Visits.Main.all] with θ h
  exact h.mono fun _ a _ _ p l => HighWindows.origin_limit a.2.fixed p l

theorem sparse : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let a := obs (Circle.exp θ) y
    ∀ δ : ℝ, essSup width volume < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s,
      average (fun i => {k : ℕ | δ < a k}.indicator (fun _ => (1:ℝ)) (i+s)) n < ε := by
  filter_upwards [Visits.Main.all] with θ h
  exact h.mono fun _ a _ q _ p => Single.sparse a.1 a.2 q p

#print axioms means
#print axioms windows
#print axioms errors
#print axioms rigidity
#print axioms simultaneous
#print axioms pairs
#print axioms exceedances
#print axioms fixed_frequency
#print axioms sparse

end SliceOscillations.Extrema.Statement
