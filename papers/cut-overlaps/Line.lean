import CutOverlaps

/-!
# Interval theorem, with the limit and the law written out

This file checks the simultaneous straightening case, including signed
similarities. A second entry uses only periodic points to detect
straightening without a coordinate as input. The two-sided law is stationary with positive letters.
Its independent splice is absolutely continuous with respect to the
actual law. There is no upper bound on the information across a cut.

The last declarations distinguish the general target from its
conditional reduction.
-/

noncomputable section
open Filter Topology Set MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components

namespace IntervalCheck

variable {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A]

def Statement (f : A → ℝ → ℝ) (p : Process A) : Prop :=
  let Y (w : Path A) : ℝ := limUnder atTop (fun n => composeMaps f n w 0)
  let χ := ∫ w, -Real.log |deriv (f (w 0)) (Y (shift 1 w))| / Real.log 2 ∂p.law
  (∀ w, Tendsto (fun n => composeMaps f n w 0) atTop (𝓝 (Y w))) ∧
  Measurable Y ∧ 0 < χ ∧
  ∃ R : ℝ, Tendsto (fun n : ℕ => entropyOf p (originalLabel f (Icc 0 1) n) / (n:ℝ))
      atTop (𝓝 R) ∧
    Ball.Hausdorff (p.law.map Y) (min 1 (R / χ))

theorem simultaneous (f : A → ℝ → ℝ)
    (inv : ∀ i, MapsTo (f i) (Icc 0 1) (Icc 0 1))
    (smooth : ∀ i, AnalyticOnNhd ℝ (f i) (Icc 0 1))
    (der : ∀ i, ∀ x ∈ Icc 0 1, 0 < |deriv (f i) x| ∧ |deriv (f i) x| < 1)
    (h : ℝ → ℝ) (m b : A → ℝ)
    (contract : ∀ i, 0 < |m i| ∧ |m i| < 1)
    (C : ℝ) (pos : 0 < C)
    (upper : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, dist (h x) (h y) ≤ C * dist x y)
    (lower : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, dist x y ≤ C * dist (h x) (h y))
    (conj : ∀ i, ∀ x ∈ Icc 0 1, h (f i x) = m i * h x + b i)
    (μ : Measure (Path A)) [IsProbabilityMeasure μ]
    (stat : ∀ j : ℤ, μ.map (shift j) = μ)
    (cut : (μ.prod μ).map (splice 0) ≪ μ)
    (positive : ∀ i : A, 0 < μ.real {w | w 0 = i}) :
    Statement f ⟨μ,inferInstance,stat,cut⟩ := by
  let q : Line.Chart f := ⟨h,m,contract,C,pos,
    fun hx hy => upper _ hx _ hy,fun hx hy => lower _ hx _ hy,by
      intro i x hx
      rw [conj i _ hx,conj i _ Line.origin]
      ring⟩
  exact Line.straight ⟨inv,smooth,der⟩ q ⟨μ,inferInstance,stat,cut⟩ positive

theorem similarities (m b : A → ℝ)
    (inv : ∀ i, MapsTo (fun x => m i * x + b i) (Icc 0 1) (Icc 0 1))
    (contract : ∀ i, 0 < |m i| ∧ |m i| < 1)
    (p : Process A) (hp : p.Positive) :
    Statement (fun i x => m i * x + b i) p :=
  Line.affine m b inv contract p hp

theorem independent (m b : A → ℝ)
    (inv : ∀ i, MapsTo (fun x => m i * x + b i) (Icc 0 1) (Icc 0 1))
    (contract : ∀ i, 0 < |m i| ∧ |m i| < 1)
    (ν : Measure A) [IsProbabilityMeasure ν] (positive : ∀ i, 0 < ν.real {i}) :
    Statement (fun i x => m i * x + b i) (Line.bernoulli ν) :=
  similarities m b inv contract _ (Line.bernoulli_positive ν positive)

/-- One family of periodic points per letter. The exponent sets
may differ. No coordinate or nontrivial separation is supplied. -/
theorem periodic (f : A → ℝ → ℝ)
    (inv : ∀ i, MapsTo (f i) (Icc 0 1) (Icc 0 1))
    (smooth : ∀ i, AnalyticOnNhd ℝ (f i) (Icc 0 1))
    (der : ∀ i, ∀ x ∈ Icc 0 1, 0 < |deriv (f i) x| ∧ |deriv (f i) x| < 1)
    (i j : A) (c : ℝ) (hc : c ∈ Icc 0 1) (fixed : f i c = c) (moves : f j c ≠ c)
    (readings : ∀ k,
      let P := if f k c = c then f j ∘ f k else f k
      ∃ d : ℝ, ∃ᶠ n : ℕ in atTop, ∃ x ∈ Icc (0:ℝ) 1,
        ((f i)^[n] ∘ P) x = x ∧
        |deriv ((f i)^[n] ∘ P) x| = |deriv (f i) c| ^ n * d)
    (μ : Measure (Path A)) [IsProbabilityMeasure μ]
    (stat : ∀ t : ℤ, μ.map (shift t) = μ)
    (cut : (μ.prod μ).map (splice 0) ≪ μ)
    (positive : ∀ k : A, 0 < μ.real {w | w 0 = k}) :
    Statement f ⟨μ,inferInstance,stat,cut⟩ := by
  have tests : Line.Tests f i j c := by
    intro k
    have pk := readings k
    dsimp only at pk
    constructor
    · intro h
      rw [if_neg h] at pk
      exact pk
    intro h
    rw [if_pos h] at pk
    exact pk
  exact tests.formula ⟨inv,smooth,der⟩ hc fixed moves ⟨μ,inferInstance,stat,cut⟩ positive

#print axioms periodic
#print axioms Line.periodic_iff
#print axioms Line.Tests.straighten
#print axioms Line.Chart.analytic_replacement
#print Line.Repeated
#print Line.Tests
#check Line.periodic_iff
#check Line.Chart.analytic_replacement
#check Line.Tests.no_angles
#print axioms simultaneous
#print axioms similarities
#print axioms independent
#print Line.Target
#print Line.Interval
#print Line.Conclusion
#print Line.Chart
#print Line.bernoulli
#print Ball.Hausdorff
#check Line.no_angles
#check Line.Frame.fixed_deviation
#check Line.Frame.location
#check Line.Frame.angle_price
#print axioms Line.Chart.no_angles
#check Line.Chart.no_angles
#check Line.possible_failure
#check Line.reduction

end IntervalCheck
