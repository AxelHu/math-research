import QuarterSlices

/-! Statements for Preprint 218. The localization U is arbitrary. The quantifiers
over directions, offsets, ambient centres and scales have no exceptions. -/

noncomputable section
set_option maxHeartbeats 550000
namespace QuarterSlices.Statement

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open SliceOscillations SliceOscillations.Rotation SliceOscillations.Branches
open SliceOscillations.Strips SliceOscillations.Certified

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

theorem finite :
    chart.ok left right = true ∧ chart.size = 232 ∧
    chart.low = 15707963042 ∧ chart.high = 3923980509433698789 :=
  ⟨accepted,sizes⟩

theorem energy :
    chart.energy left right ≤ exponent * (Real.pi / 2) * Real.log 125 :=
  angular_mean

theorem exponents :
    exponent = 3923980509433698789 / 15707963042000000000 ∧
    0 < exponent ∧ exponent < 249809/1000000 ∧ (249809/1000000:ℝ) < 1/4 :=
  ⟨rfl,threshold⟩

theorem cap {a b : Point} {m : ℕ} {v : Circle} {t : ℝ} (ha : a.valid) (hb : b.valid)
    (h : rowCheck a b m) (u : Chart.coordinate v t) (p : a.val < t) (q : t < b.val) :
    ∀ y, count v y univ 1 ≤ m :=
  Digits.cap ha hb h u p q

theorem angular {σ : ℝ} (h : exponent < σ) :
    ∀ᶠ k : ℕ in atTop, ∀ v : Circle,
    (∑ i ∈ Finset.range k, Real.log (QuarterSlices.Orbit.bound (v * spin i))) ≤
      (k:ℝ) * (σ * Real.log 125) :=
  QuarterSlices.Orbit.average h

theorem long_stretches {σ : ℝ} (h : exponent < σ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (v : Circle) (y : ℝ) (U : Set ℂ) (n : ℕ),
      (count v y U (n+k):ℝ) ≤ count v y U n * ((125:ℝ)^σ)^k :=
  eventually_atTop.mp (Estimates.eventual h)

theorem growth_and_cover {σ : ℝ} (h : exponent < σ) :
    ∃ C : ℝ, 1 ≤ C ∧
    (∀ (v : Circle) (y : ℝ) (U : Set ℂ) (n k : ℕ),
      count v y U n ≤ count v y U (n+k) ∧
      (count v y U (n+k):ℝ) ≤ C * count v y U n * ((125:ℝ)^σ)^k) ∧
    ∀ (v : Circle) (y : ℝ) (z : ℂ) (δ R : ℝ), 0 < δ → δ ≤ R →
    ∃ F : Finset ℂ, ↑F ⊆ slice v y ∩ closedBall z R ∧
      (F.card:ℝ) ≤ C * ((125:ℝ)^σ)^2 * (R/δ)^σ ∧
      ∀ x ∈ slice v y ∩ closedBall z R, ∃ w ∈ F, dist x w ≤ δ :=
  Estimates.cover h

theorem dimensions (v : Circle) (y : ℝ) :
    (assouadExponents (slice v y)).Nonempty ∧
    sInf (assouadExponents (slice v y)) ≤ exponent ∧
    dimH (slice v y) ≤ ENNReal.ofReal exponent ∧
    ∀ σ : ℝ, exponent < σ → hausdorffMeasure σ (slice v y) = 0 :=
  ⟨(assouad v y).1,(assouad v y).2,hausdorff v y,fun _ p => Estimates.vanishes p v y⟩

theorem below_quarter (v : Circle) (y : ℝ) :
    sInf (assouadExponents (slice v y)) < 249809/1000000 ∧
    hausdorffMeasure (249809/1000000) (slice v y) = 0 ∧
    hausdorffMeasure (1/4) (slice v y) = 0 :=
  ⟨(assouad v y).2.trans_lt threshold.2.1,Estimates.vanishes threshold.2.1 v y,
   Estimates.vanishes (threshold.2.1.trans threshold.2.2) v y⟩

theorem old_graph_certificate :
    Graph.good Graph.scores SliceOscillations.Certified.Data.chart = true ∧
    Graph.legal Graph.start Graph.follow = true ∧ Graph.follow.length = 83 ∧
    Graph.finish Graph.start Graph.follow = Graph.start ∧
    Graph.cost Graph.start Graph.follow = Graph.P :=
  ⟨Graph.verified,Graph.checked⟩

theorem exact_graph_rate :
    0 < Graph.growth ∧ Graph.growth < 14999985/4000000 ∧
    Graph.growth^83 = (431024522450040081719786159237660997058560000000:ℝ) ∧
    (∀ (i j : ℤ) (k m : ℕ), Graph.Walk i k j m → m^83 ≤ 11^83 * Graph.P^k) ∧
    (∀ k : ℕ, Graph.Walk Graph.start (83*k) Graph.start (Graph.P^k)) ∧
    ∀ C r : ℝ, 0 ≤ r →
      (∀ (i j : ℤ) (k m : ℕ), Graph.Walk i k j m → (m:ℝ) ≤ C * r^k) →
      Graph.growth ≤ r := by
  refine ⟨Graph.growth_pos, Graph.improvement, ?_, fun _ _ _ _ w => w.upper Graph.verified,
    Graph.repeats Graph.cycle, fun _ _ => Graph.optimal⟩
  rw [Graph.growth_eq]
  norm_num [Graph.P]

theorem all_depths (v : Circle) (y : ℝ) (U : Set ℂ) (n k : ℕ) :
    (count v y U (n+k):ℝ) ≤ 11 * count v y U n * Graph.growth^k :=
  Graph.explicit v y U n k

#print axioms finite
#print axioms energy
#print axioms exponents
#print axioms cap
#print axioms angular
#print axioms long_stretches
#print axioms growth_and_cover
#print axioms dimensions
#print axioms below_quarter
#print axioms old_graph_certificate
#print axioms exact_graph_rate
#print axioms all_depths

end QuarterSlices.Statement
