import RowWalk.Average
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # A stationary law by compact averaging -/

noncomputable section
open Filter Real Set
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Escape
open MeasureTheory FlagRecovery.Barrier RowWalk
open FlagRecovery.Barrier.Irreducible

section Mix

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {J : Type*} {s : Finset J} {q : J → ℝ}
open scoped BoundedContinuousFunction

def blend (s : Finset J) (q : J → ℝ) (hp : ∀ j ∈ s, 0 ≤ q j)
    (h : ∑ j ∈ s, q j = 1) (ν : J → ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨∑ j ∈ s, ENNReal.ofReal (q j) • (ν j : Measure X),by
    constructor
    simp only [Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,
      ← ENNReal.ofReal_sum_of_nonneg hp,h,ENNReal.ofReal_one]⟩

lemma blend_test (hp : ∀ j ∈ s, 0 ≤ q j) (h : ∑ j ∈ s, q j = 1)
    (ν : J → ProbabilityMeasure X) (f : X →ᵇ ℝ) :
    ∫ x, f x ∂(blend s q hp h ν : Measure X) =
      ∑ j ∈ s, q j * ∫ x, f x ∂(ν j : Measure X) := by
  rw [blend,ProbabilityMeasure.coe_mk,integral_finset_sum_measure]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_smul_measure,ENNReal.toReal_ofReal (hp j hj),smul_eq_mul]
  · intro j _
    exact (f.integrable _).smul_measure ENNReal.ofReal_ne_top

omit [MetricSpace X] [BorelSpace X] in
theorem blend_set (hp : ∀ j ∈ s, 0 ≤ q j) (h : ∑ j ∈ s, q j = 1)
    (ν : J → ProbabilityMeasure X) (E : Set X) :
    (blend s q hp h ν : Measure X).real E = ∑ j ∈ s, q j * (ν j : Measure X).real E := by
  rw [blend,ProbabilityMeasure.coe_mk,measureReal_def,Measure.finset_sum_apply,
    ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hp j hj)]
    rfl
  · intro j _
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

def cesaro (ν : ℕ → ProbabilityMeasure X) (n : ℕ) :=
  blend (Finset.range (n+1)) (fun _ ↦ ((n+1:ℕ):ℝ)⁻¹) (fun _ _ ↦ by positivity)
    (by simp [show (n:ℝ)+1 ≠ 0 by positivity]) ν

lemma cesaro_test (ν : ℕ → ProbabilityMeasure X) (n : ℕ) (f : X →ᵇ ℝ) :
    ∫ x, f x ∂(cesaro ν n : Measure X) =
      ((n+1:ℕ):ℝ)⁻¹ * ∑ j ∈ Finset.range (n+1), ∫ x, f x ∂(ν j : Measure X) := by
  rw [cesaro,blend_test,Finset.mul_sum]

end Mix

section Transition

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p]
    {D : L → C(X,X)}
open scoped BoundedContinuousFunction

def push (p : Measure L) [IsProbabilityMeasure p] (D : L → C(X,X))
    (ν : ProbabilityMeasure X) :=
  blend Finset.univ (fun i ↦ p.real {i}) (fun _ _ ↦ measureReal_nonneg)
    (Address.sum_weights p) (fun i ↦ ν.map (D i).continuous.measurable.aemeasurable)

lemma push_test (p : Measure L) [IsProbabilityMeasure p] (D : L → C(X,X))
    (ν : ProbabilityMeasure X) (f : X →ᵇ ℝ) :
    ∫ x, f x ∂(push p D ν : Measure X) =
      ∑ i, p.real {i} * ∫ x, f.compContinuous (D i) x ∂(ν : Measure X) := by
  rw [push,blend_test]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun a ↦ p.real {i} * a) ?_
  exact integral_map (D i).continuous.measurable.aemeasurable
    f.continuous.measurable.aestronglyMeasurable

lemma push_event (p : Measure L) [IsProbabilityMeasure p] (D : L → C(X,X))
    (ν : ProbabilityMeasure X) {E : Set X} (hE : MeasurableSet E) :
    (push p D ν : Measure X).real E =
      ∑ i, p.real {i} * (ν : Measure X).real (D i ⁻¹' E) := by
  rw [push,blend_set]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun a ↦ p.real {i} * a) ?_
  exact congrArg ENNReal.toReal (ν.map_apply' (D i).continuous.measurable.aemeasurable hE)

lemma push_cesaro (p : Measure L) [IsProbabilityMeasure p] (D : L → C(X,X))
    (ν : ℕ → ProbabilityMeasure X) (f : X →ᵇ ℝ) (n : ℕ) :
    ∫ x, f x ∂(push p D (cesaro ν n) : Measure X) =
      ((n+1:ℕ):ℝ)⁻¹ * ∑ j ∈ Finset.range (n+1), ∫ x, f x ∂(push p D (ν j) : Measure X) := by
  simp only [push_test,cesaro_test,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

def integralAt (ν : ℕ → ProbabilityMeasure X) (f : X →ᵇ ℝ) (n : ℕ) :=
  ∫ x, f x ∂(ν n : Measure X)

theorem boundary {ν : ℕ → ProbabilityMeasure X} (step : ∀ n, ν (n+1) = push p D (ν n))
    (f : X →ᵇ ℝ) (n : ℕ) :
    (∫ x, f x ∂(push p D (cesaro ν n) : Measure X)) -
      (∫ x, f x ∂(cesaro ν n : Measure X)) =
      ((n+1:ℕ):ℝ)⁻¹ * (integralAt ν f (n+1) - integralAt ν f 0) := by
  rw [push_cesaro,cesaro_test,← mul_sub]
  simp only [← step]
  have h := Finset.sum_range_succ' (integralAt ν f) (n+1)
  rw [Finset.sum_range_succ] at h
  congr 1
  change (∑ j ∈ Finset.range (n+1), integralAt ν f (j+1)) -
    (∑ j ∈ Finset.range (n+1), integralAt ν f j) = _
  linarith

end Transition

section Invariant

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p]
    {D : L → C(X,X)}
open scoped BoundedContinuousFunction

lemma inv_size : Tendsto (fun n : ℕ ↦ ((n+1:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

omit [BorelSpace X] in
lemma integralAt_bound (ν : ℕ → ProbabilityMeasure X) (f : X →ᵇ ℝ) (n : ℕ) :
    ‖integralAt ν f n‖ ≤ ‖f‖ := by
  have h := norm_integral_le_of_norm_le_const
    (μ := (ν n : Measure X)) (f := fun x ↦ f x)
    (Eventually.of_forall (fun x ↦ f.norm_coe_le_norm x))
  simpa only [probReal_univ,mul_one] using h

theorem asymptotic {ν : ℕ → ProbabilityMeasure X} (step : ∀ n, ν (n+1) = push p D (ν n))
    (f : X →ᵇ ℝ) :
    Tendsto (fun n ↦ (∫ x, f x ∂(push p D (cesaro ν n) : Measure X)) -
      (∫ x, f x ∂(cesaro ν n : Measure X))) atTop (𝓝 0) := by
  have hc := inv_size.mul_const (‖f‖+‖f‖)
  rw [zero_mul] at hc
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
    (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
  rw [boundary step,norm_mul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ ((n+1:ℕ):ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (integralAt_bound _ _ _) (integralAt_bound _ _ _))) (by positivity)

variable [CompactSpace X]

theorem stationary (p : Measure L) [IsProbabilityMeasure p] (D : L → C(X,X)) (x : X) :
    ∃ ν : ProbabilityMeasure X, (push p D ν : Measure X) = (ν : Measure X) := by
  let ν : ℕ → ProbabilityMeasure X :=
    Nat.rec (motive := fun _ ↦ ProbabilityMeasure X) ⟨Measure.dirac x,inferInstance⟩
      (fun _ m ↦ push p D m)
  have step (n : ℕ) : ν (n+1) = push p D (ν n) := rfl
  obtain ⟨μ,_,j,hj,hm⟩ := (isCompact_univ (X := ProbabilityMeasure X)).tendsto_subseq
    (x := cesaro ν) (fun _ ↦ mem_univ _)
  refine ⟨μ,ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩
  have conv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm
  have h₁ := (asymptotic step f).comp hj.tendsto_atTop
  have h₂ : Tendsto (fun k ↦ ∫ z, f z ∂(push p D (cesaro ν (j k)) : Measure X))
      atTop (𝓝 (∫ z, f z ∂(push p D μ : Measure X))) := by
    simp only [push_test]
    exact tendsto_finset_sum _ fun i _ ↦ (conv (f.compContinuous (D i))).const_mul _
  exact sub_eq_zero.mp (tendsto_nhds_unique (h₂.sub (conv f)) h₁)

end Invariant

end Escape
end
