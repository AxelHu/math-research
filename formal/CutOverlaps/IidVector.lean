import CutOverlaps.IidFormula

/-! The interval corollary with a vector of real numbers as input.
For each product, sum over its spellings inside the logarithm. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts MeasureTheory
open scoped Classical
namespace CutOverlaps.Line.Iid

variable {A : Type*} [Fintype A] [Nonempty A] {f : A → ℝ → ℝ}

def vectorMass (q : A → ℝ) (f : A → ℝ → ℝ) (n : ℕ) (P : segment → ℝ) : ℝ :=
  ∑ w : Word A n with label f w = P, ∏ j, q (w j)

def vectorEntropy (q : A → ℝ) (f : A → ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ P ∈ products f n, vectorMass q f n P * bits (vectorMass q f n P)

def lyapunov (q : A → ℝ) (f : A → ℝ → ℝ) (μ : Measure segment) :=
  ∑ i, q i * ∫ x, bits |deriv (f i) x| ∂μ

def Fixed (q : A → ℝ) (sys : Interval f) (μ : Measure segment) : Prop :=
  μ = ∑ i, ENNReal.ofReal (q i) • μ.map (action sys i)

theorem vector (sys : Interval f) (moves : ¬ ∃ x ∈ segment, ∀ a, f a x = x)
    (q : A → ℝ) (pos : ∀ i, 0 < q i) (total : ∑ i, q i = 1) :
    (∃! μ : Measure segment, IsProbabilityMeasure μ ∧ Fixed q sys μ) ∧
    ∀ μ : Measure segment, IsProbabilityMeasure μ → Fixed q sys μ →
      0 < lyapunov q f μ ∧ ∃ R : ℝ,
        Tendsto (fun n : ℕ => vectorEntropy q f n / (n:ℝ)) atTop (𝓝 R) ∧
        Ball.Hausdorff (μ.map (Subtype.val : segment → ℝ)) (min 1 (R / lyapunov q f μ)) := by
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  letI := probability_law q pos total
  have positive (i : A) : 0 < (law q).real {i} := by rw [letter q pos]; exact pos i
  have coeff (i : A) : law q {i} = ENNReal.ofReal (q i) := by
    exact (ENNReal.ofReal_toReal (measure_ne_top (law q) {i})).symm.trans
      (congrArg ENNReal.ofReal (letter q pos i))
  have eq : Invariant (law q) sys = Fixed q sys := by
    funext μ
    simp only [Invariant,Fixed,coeff]
  have meas := (sys.independent moves (law q) positive).2.1
  refine ⟨by rw [← eq]; exact unique (law q) sys meas,?_⟩
  intro μ prob fixed
  rw [← eq] at fixed
  have result := formula (law q) sys μ moves positive fixed
  simpa only [chi,shannon,mass,weight,letter q pos,vectorEntropy,vectorMass,lyapunov] using result

end CutOverlaps.Line.Iid
