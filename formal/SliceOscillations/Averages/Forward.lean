import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! A stationary positive operator on representatives of integrable functions.
The identities only need to hold almost everywhere. -/

noncomputable section
set_option maxHeartbeats 360000
namespace SliceOscillations.Averages.Forward

open MeasureTheory Measure Function Real Set Filter Topology Metric
open scoped NNReal ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

structure Stationary (μ : Measure X) (P : (X → ℝ) → X → ℝ) : Prop where
  maps : ∀ {f}, Integrable f μ → Integrable (P f) μ
  mono : ∀ {f g}, Integrable f μ → Integrable g μ → f ≤ᵐ[μ] g → P f ≤ᵐ[μ] P g
  constants : ∀ c : ℝ, P (fun _ => c) =ᵐ[μ] fun _ => c
  add : ∀ {f g}, Integrable f μ → Integrable g μ →
    P (fun x => f x + g x) =ᵐ[μ] fun x => P f x + P g x
  mass : ∀ {f}, Integrable f μ → ∫ x, P f x ∂μ = ∫ x, f x ∂μ

structure Orbit (μ : Measure X) (P : (X → ℝ) → X → ℝ) (r : ℕ → X → ℝ) : Prop where
  measurable : ∀ n, Measurable (r n)
  integrable : ∀ n, Integrable (r n) μ
  nonneg : ∀ᵐ x ∂μ, 0 ≤ r 0 x
  next : ∀ n, P (r n) =ᵐ[μ] r (n+1)

def partialSum (r : ℕ → X → ℝ) (t : ℝ) (n : ℕ) (x : X) :=
  ∑ j ∈ Finset.range n, (r j x + -t)

variable {P : (X → ℝ) → X → ℝ} {r : ℕ → X → ℝ}

omit [MeasurableSpace X] in
theorem plus (r : ℕ → X → ℝ) (t : ℝ) (n : ℕ) :
    partialSum r t (n+1) = fun x => partialSum r t n x + (r n x + -t) := by
  funext x
  exact Finset.sum_range_succ _ _

theorem measurable (o : Orbit μ P r) (t : ℝ) (n : ℕ) : Measurable (partialSum r t n) :=
  Finset.measurable_sum _ (fun j _ => (o.measurable j).add measurable_const)

variable [IsFiniteMeasure μ]

theorem integrable (o : Orbit μ P r) (t : ℝ) (n : ℕ) :
    Integrable (partialSum r t n) μ :=
  integrable_finset_sum _ (fun j _ => (o.integrable j).add (integrable_const _))

theorem shifted (p : Stationary μ P) (o : Orbit μ P r) (t : ℝ) (n : ℕ) :
    P (fun x => r n x + -t) =ᵐ[μ] fun x => r (n+1) x + -t := by
  filter_upwards [p.add (o.integrable n) (integrable_const (-t)),o.next n,p.constants (-t)]
    with x a b c
  exact a.trans (congrArg₂ (· + ·) b c)

theorem recur (p : Stationary μ P) (o : Orbit μ P r) (t : ℝ) (k : ℕ) :
    ∀ᵐ x ∂μ, partialSum r t (k+1) x = r 0 x - t + P (partialSum r t k) x := by
  induction k with
  | zero =>
    have e : partialSum r t 0 = fun _ => 0 := by funext x; simp [partialSum]
    rw [plus,e]
    filter_upwards [p.constants 0] with x h
    simp only [h,zero_add,add_zero,sub_eq_add_neg]
  | succ k ih =>
    have a := p.add (integrable o t k) ((o.integrable k).add (integrable_const (-t)))
    filter_upwards [ih,a,shifted p o t k] with x h u v
    change P (fun z => partialSum r t k z + (r k z + -t)) x =
      P (partialSum r t k) x + P (fun z => r k z + -t) x at u
    rw [← plus] at u
    rw [plus r t (k+1),u,v]
    dsimp only
    rw [h,add_assoc]

end SliceOscillations.Averages.Forward
