import SliceOscillations.Visits

/-! Uniform gaps, unrestricted observation windows and their limits.
The clock offsets in the finite family theorem are independent. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Visits.Statement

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

def typicalInput (v : Circle) (y : ℝ) : Prop :=
  0 < ((sigma v).rnDeriv volume y).toReal ∧
    ∀ l u : ℝ, l ≤ u → Tendsto (Averages.Offsets.interval v y l u)
      atTop (𝓝 ((u-l)*((sigma v).rnDeriv volume y).toReal))

def cap := essSup (fun x : Torus => volume.real (N (e x))) volume

def average (a : ℕ → ℝ) (n : ℕ) := (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, a i

def low (v : Circle) (a : ℕ → ℝ) {d : ℕ} (l : Fin d → ℕ) (u : Circle) (ε : ℝ)
    (s : ℕ) :=
  average (fun i => {k : ℕ | dist (v * spin k) u < ε ∧ ∀ j, |a (k+l j)| < ε}.indicator
    (fun _ => (1:ℝ)) (i+s))

def high (a : ℕ → ℝ) (δ : ℝ) (s : ℕ) :=
  average (fun i => {k : ℕ | δ < a k}.indicator (fun _ => (1:ℝ)) (i+s))

def energy (a : ℕ → ℝ) (s k n : ℕ) :=
  average (fun i => (a (i+s+k) - a (i+s))^2) n / 2

def statistic (a : ℕ → ℝ) (V : Set Torus) (n s r : ℕ) :=
  average (fun j => V.indicator
    (fun x => Real.sqrt (energy a s (r+j) n / ‖x‖) / ‖x‖) ((r+j) • Rotation.shift))

theorem typical : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    typicalInput (Circle.exp θ) y := LocalControl.all

theorem family (d : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∃ B : ℕ, ∀ (v : Fin d → Circle) (y : Fin d → ℝ), (∀ j, typicalInput (v j) (y j)) →
      ∃ N : ℕ, ∀ s : Fin d → ℕ, (∀ j, N ≤ s j) → ∀ x u : Circle, ∃ k ≤ B,
        dist (x * spin k) u < ε ∧ ∀ j, |obs (v j) (y j) (s j+k)| < ε :=
  CommonGap.all d p

theorem gaps (d : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∃ B : ℕ, ∀ {v : Circle} {y : ℝ}, typicalInput v y →
      ∃ N : ℕ, ∀ s ≥ N, ∀ (l : Fin d → ℕ) (u : Circle), ∃ k ≤ B,
        dist (v * spin (s+k)) u < ε ∧ ∀ j, |obs v y (s+k+l j)| < ε :=
  CommonGap.one d p

theorem frequency (d : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {v : Circle} {y : ℝ}, typicalInput v y →
      ∀ᶠ n in atTop, ∀ (s : ℕ) (l : Fin d → ℕ) (u : Circle),
        c < low v (obs v y) l u ε s n :=
  Main.unrestricted d p

theorem abstract_frequency (d : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {v : Circle} {a : ℕ → ℝ}, Orbit.GrowingWindows.Law v a →
      ∀ A : ℕ, ∀ᶠ n in atTop, ∀ (l : Fin d → ℕ) (s : ℕ), (∀ j, s+l j ≤ A*n) →
        ∀ u : Circle, c < low v a l u ε s n :=
  MovingVisits.all d p

theorem positive {δ : ℝ} (p : δ < cap) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
      let a := obs (Circle.exp θ) y
      ∀ A : ℕ, ∀ᶠ n in atTop, ∀ s ≤ A*n, c < high a δ s n := by
  obtain ⟨b,q,t⟩ := HighCounts.all p
  refine ⟨b,q,?_⟩
  filter_upwards [Main.all] with θ h
  exact h.mono fun _ a => t a.2.growing

theorem sparse : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let a := obs (Circle.exp θ) y
    ∀ δ : ℝ, cap < δ → ∀ (A : ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ n in atTop, ∀ s ≤ A*n, high a δ s n < ε := by
  filter_upwards [Main.all] with θ h
  exact h.mono fun _ a _ p A _ q => Threshold.sparse a.2.growing p A q

theorem boundary : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let a := obs (Circle.exp θ) y
    ∀ A : ℕ, IsLUB {δ : ℝ | ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n in atTop, ∀ s ≤ A*n, c < high a δ s n} cap := by
  filter_upwards [Main.all] with θ h
  exact h.mono fun _ a => Threshold.exact_cap a.2.growing

theorem first_run : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let v := Circle.exp θ
    let a := obs v y
    ∀ δ : ℝ, 0 < δ → δ < cap → ∀ (u : Circle) (ε : ℝ), 0 < ε →
      ∃ r : ℕ → ℕ, (∀ n, dist (v * spin (r n)) u < ε ∧ ∀ j < n, |a (r n+j)| < δ) ∧
        (∀ n s, dist (v * spin s) u < ε → (∀ j < n, |a (s+j)| < δ) → r n ≤ s) ∧
        (∀ A : ℕ, ∀ᶠ n in atTop, A*n < r n) := by
  filter_upwards [Main.all] with θ h
  exact h.mono fun _ a _ p q u _ t => LateRuns.first a.2.growing p q u t

theorem fixed_collapse : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let v := Circle.exp θ
    let a := obs v y
    ∀ (n r m L : ℕ) (u : Circle) (ε : ℝ), 0 < ε →
      ∃ s ≥ L, dist (v * spin s) u < ε ∧ ∀ V : Set Torus, statistic a V n s r m < ε := by
  filter_upwards [Main.all] with θ h
  exact h.mono fun _ a n r m L u _ p => Collapse.late a.2.growing n r m L u p

theorem diagonal_collapse : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let v := Circle.exp θ
    let a := obs v y
    ∀ (L : ℕ → ℕ) (u : Circle), ∃ s : ℕ → ℕ, (∀ n, L n ≤ s n) ∧
      Tendsto (fun n => v * spin (s n)) atTop (𝓝 u) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ V : Set Torus, statistic a V n (s n) 0 n < ε := by
  filter_upwards [Main.all] with θ h
  exact h.mono fun _ a => Collapse.diagonal a.2.growing

#print axioms typical
#print axioms family
#print axioms gaps
#print axioms frequency
#print axioms abstract_frequency
#print axioms positive
#print axioms sparse
#print axioms boundary
#print axioms first_run
#print axioms fixed_collapse
#print axioms diagonal_collapse

end SliceOscillations.Visits.Statement
