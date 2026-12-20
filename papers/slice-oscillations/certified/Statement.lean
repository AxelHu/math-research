import SliceOscillations.Certified

/-! Standalone statements for the signed slope certificate. Counts retain different
addresses at overlaps. The subset U is arbitrary and fixed across levels. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Certified.Statement

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

abbrev Space := Torus × (ℕ → ℝ)

def a (x : Torus) (y : ℝ) (n : ℕ) :=
  (125/169:ℝ)^n * GPBranchCount.count (e x) y univ n /
    ((sigma (e x)).rnDeriv volume y).toReal

def turn (n : ℕ) (x : Torus) := x + n • Rotation.shift

def advance (n : ℕ) (p : Space) : Space := (turn n p.1,fun j => p.2 (n+j))

def X (x : Torus) (y : ℝ) : Set Space :=
  {p | ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
    Tendsto (fun j => advance (s j) (x,a x y)) atTop (𝓝 p)}

def lam : ℝ := 15/4

def improved : ℝ := 14999985/4000000

def s : ℝ := Real.log lam / Real.log 125

def t : ℝ := Real.log improved / Real.log 125

def q : ℝ := 125 / 169

def factor (k : ℕ) := min (10 * (q * lam)^k) (11 * (q * improved)^k)

theorem certificate : Tree.Good Data.chart = true := Check.accepted

theorem exponents :
    0 < t ∧ t < s ∧ s < 11/40 ∧ (125:ℝ)^t = improved ∧ (125:ℝ)^s = lam :=
  ⟨Exponent.dim_pos,Exponent.improved,Exponent.strict,Exponent.precise,Exponent.identity⟩

theorem counts (v : Circle) (y : ℝ) (U : Set ℂ) (n k : ℕ) :
    count v y U n ≤ count v y U (n+k) ∧
    count v y U (n+1) ≤ 13 * count v y U n ∧
    count v y U (n+2) ≤ count v y U n * 52 ∧
    count v y U (n+k) * 4^k ≤ 10 * count v y U n * 15^k ∧
    count v y U (n+k) * 4000000^k ≤ 11 * count v y U n * 14999985^k :=
  Main.pair v y U n k

theorem refinement (v : Circle) (y : ℝ) (U : Set ℂ) (n k : ℕ) :
    (count v y U (n+k):ℝ) ≤ min (10 * lam^k) (11 * improved^k) * count v y U n :=
  Main.upper v y U n k

theorem covering (v : Circle) (y : ℝ) (z : ℂ) {δ R : ℝ} (p : 0 < δ) (d : δ ≤ R) :
    ∃ F : Finset ℂ, ↑F ⊆ slice v y ∩ closedBall z R ∧
      (F.card:ℝ) ≤ (1125/8) * (R/δ)^s ∧
      ∀ w ∈ slice v y ∩ closedBall z R, ∃ u ∈ F, dist w u ≤ δ :=
  Covers.uniform v y z p d

theorem strict_covering (v : Circle) (y : ℝ) (z : ℂ) {δ R : ℝ} (p : 0 < δ) (d : δ ≤ R) :
    ∃ F : Finset ℂ, ↑F ⊆ slice v y ∩ closedBall z R ∧
      (F.card:ℝ) ≤ (11 * improved^2) * (R/δ)^t ∧
      ∀ w ∈ slice v y ∩ closedBall z R, ∃ u ∈ F, dist w u ≤ δ :=
  Covers.sharper v y z p d

theorem geometry (v : Circle) (y : ℝ) :
    dimH (slice v y) ≤ ENNReal.ofReal t ∧
    hausdorffMeasure t (slice v y) ≤ ENNReal.ofReal (11 * (25:ℝ)^t) ∧
    hausdorffMeasure s (slice v y) = 0 :=
  Main.geometry v y

theorem local_measure (v : Circle) (y : ℝ) (z : ℂ) {R : ℝ} (p : 0 < R) :
    hausdorffMeasure t (slice v y ∩ closedBall z R) ≤
      ENNReal.ofReal (11 * improved * R^t) :=
  Critical.ball v y z p

theorem lengths (v : Circle) (n k : ℕ) :
    volume.real (N (v * spin (n+k))) ≤ factor k * volume.real (N (v * spin n)) :=
  Applications.angular v n k

theorem sample (x : Torus) (y : ℝ) (n k : ℕ) :
    a x y (n+k) ≤ factor k * a x y n :=
  Applications.sample (e x) y n k

theorem limits (x : Torus) (y : ℝ) (p : Space) (m : p ∈ X x y) (n k : ℕ) :
    p.2 (n+k) ≤ factor k * p.2 n := by
  obtain ⟨_,h,c⟩ := m
  have u : p ∈ Paths.Order.actual x y := Paths.Limits.enters h c
  exact Applications.actual u n k

#print axioms certificate
#print axioms exponents
#print axioms counts
#print axioms refinement
#print axioms covering
#print axioms strict_covering
#print axioms geometry
#print axioms local_measure
#print axioms lengths
#print axioms sample
#print axioms limits

end SliceOscillations.Certified.Statement
