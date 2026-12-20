import SliceOscillations.Strips

/-! Standalone statements for the strip estimates. Counts retain different
addresses at overlaps. The subset U is arbitrary and fixed across levels. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Strips.Statement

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

def l (z : Torus) := volume.real (N (e z))

def growth : ℝ := Real.exp (Real.log 36400 / 6)

def s : ℝ := Real.log growth / Real.log 125

def q : ℝ := 125 / 169

def ratioLaw (u : ℕ → ℝ) : Prop :=
  (u = 0 ∨ ∀ i, 0 < u i) ∧
  (∀ i, u (i+1) ≤ (13*q) * u i) ∧
  (∀ i, u (i+2) ≤ (52*q^2) * u i) ∧
  ∀ i k, q^k * u i ≤ u (i+k) ∧
    u (i+k) ≤ (13 / growth * (q * growth)^k) * u i

theorem constants : 0 < growth ∧ growth^6 = 36400 ∧ growth < 6 ∧ 0 < s ∧ (125:ℝ)^s = growth :=
  ⟨Rate.pos,Rate.sixth,Rate.small,Rate.power_pos,Rate.identity⟩

theorem finite (v : Circle) (y : ℝ) (U : Set ℂ) (n k : ℕ) :
    count v y U n ≤ count v y U (n+k) ∧
    count v y U (n+1) ≤ 13 * count v y U n ∧
    count v y U (n+2) ≤ count v y U n * 52 ∧
    count v y U (n+k+1)^6 ≤ (13 * count v y U n)^6 * 36400^k ∧
    (count v y U (n+k+1):ℝ) ≤ 13 * count v y U n * growth^k :=
  ⟨Local.lower v y U n k,Main.local_one v y U n,Main.local_two v y U n,
    Main.local_sixth v y U n k,Main.local_rate v y U n k⟩

theorem attained : ∃ y : ℝ, count 1 y univ 0 = 1 ∧ count 1 y univ 1 = 13 :=
  Main.sharp

theorem covers (v : Circle) (y : ℝ) (z : ℂ) {δ R : ℝ} (p : 0 < δ) (d : δ ≤ R) :
    ∃ F : Finset ℂ, ↑F ⊆ slice v y ∩ closedBall z R ∧
      (F.card:ℝ) ≤ (13 * growth) * (R/δ)^s ∧
      ∀ w ∈ slice v y ∩ closedBall z R, ∃ u ∈ F, dist w u ≤ δ :=
  Cover.uniform v y z p d

theorem hausdorff (v : Circle) (y : ℝ) :
    hausdorffMeasure s (slice v y) ≤
    ENNReal.ofReal ((25:ℝ)^s) * ENNReal.ofReal (13 / growth) ∧
    dimH (slice v y) ≤ ENNReal.ofReal s :=
  ⟨Fibres.content v y,Fibres.dimension v y⟩

theorem controlled {u : ℕ → ℝ} (h : Records.Controlled u) : ratioLaw u :=
  ⟨Records.split h,Records.one h,h.two,fun i k => ⟨h.lower i k,h.upper i k⟩⟩

theorem lengths (v : Circle) : ratioLaw (fun i => volume.real (N (v * spin i))) :=
  controlled (Lengths.all v)

theorem angular (x : Torus) : ratioLaw (fun i => l (turn i x)) :=
  controlled (Lengths.graph x)

theorem samples (x : Torus) (y : ℝ) : ratioLaw (a x y) :=
  controlled ⟨Samples.nonnegative (e x) y,Samples.lower (e x) y,Samples.upper (e x) y,
    Samples.two (e x) y⟩

theorem limits (x : Torus) (y : ℝ) (p : Space) (m : p ∈ X x y) : ratioLaw p.2 := by
  obtain ⟨_,h,c⟩ := m
  have t : p ∈ Paths.Order.actual x y := Paths.Limits.enters h c
  exact controlled (Records.actual t)

#print axioms constants
#print axioms finite
#print axioms attained
#print axioms covers
#print axioms hausdorff
#print axioms controlled
#print axioms lengths
#print axioms angular
#print axioms samples
#print axioms limits

end SliceOscillations.Strips.Statement
