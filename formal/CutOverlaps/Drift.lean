import CutOverlaps.Peak
import Mathlib.Dynamics.Ergodic.Ergodic

/-! A one-sided ergodic estimate from the weak maximal theorem.
Unbounded excess over a proposed linear budget is invariant.
The maximal bound and ergodicity rule it out above the mean. -/

noncomputable section
open Set MeasureTheory Filter Topology
namespace CutOverlaps.Drift

variable {X : Type*} {T : X → X} {f : X → ℝ} {a : ℝ}

def total (T : X → X) (f : X → ℝ) (n : ℕ) (x : X) :=
  ∑ i ∈ Finset.range n, f (T^[i] x)

def excess (T : X → X) (f : X → ℝ) (a : ℝ) (k : ℕ) :=
  {x | ∃ n : ℕ, (k:ℝ)+n*a < total T f n x}

theorem step (T : X → X) (f : X → ℝ) (n : ℕ) (x : X) :
    total T f (n+1) x = total T f n (T x) + f x := by
  rw [total,Finset.sum_range_succ']
  simp only [total,Function.iterate_succ_apply,Function.iterate_zero_apply]

theorem invariant (T : X → X) (f : X → ℝ) (a : ℝ) :
    T ⁻¹' (⋂ k, excess T f a k) = ⋂ k, excess T f a k := by
  ext x
  simp only [mem_preimage,mem_iInter,excess,mem_setOf_eq]
  constructor
  · intro h k
    obtain ⟨m,big⟩ := exists_nat_gt ((k:ℝ)+a-f x)
    obtain ⟨n,hit⟩ := h m
    exact ⟨n+1,by rw [step,Nat.cast_succ]; linarith only [big,hit]⟩
  intro h k
  obtain ⟨m,big⟩ := exists_nat_gt ((k:ℝ)+f x-a)
  obtain ⟨n,hit⟩ := h m
  cases n with
  | zero =>
    simp [total] at hit
    exact (not_lt_of_ge (Nat.cast_nonneg m) hit).elim
  | succ n =>
    rw [step,Nat.cast_succ] at hit
    exact ⟨n,by linarith only [big,hit]⟩

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem measurable (mT : Measurable T) (mf : Measurable f) (a : ℝ) (k : ℕ) :
    MeasurableSet (excess T f a k) := by
  simp only [excess,setOf_exists]
  refine MeasurableSet.iUnion fun n => measurableSet_lt measurable_const ?_
  exact Finset.measurable_fun_sum _ (fun i _ => mf.comp (mT.iterate i))

theorem null (h : Ergodic T μ) (mf : Measurable f) (it : Integrable f μ)
    (nn : ∀ x, 0 ≤ f x) (above : (∫ x, f x ∂μ) < a) :
    μ (⋂ k, excess T f a k) = 0 := by
  have pos := (integral_nonneg nn).trans_lt above
  have est := maximal_weak h.toMeasurePreserving mf it nn pos
  have small := est.trans_lt ((div_lt_one pos).mpr above)
  have cover : (⋂ k, excess T f a k) ⊆
      {x | ∃ n : ℕ, 0 < n ∧ (n:ℝ)*a < total T f n x} := by
    intro x hx
    obtain ⟨n,p⟩ := mem_iInter.mp hx 0
    cases n with
    | zero => simp [total] at p
    | succ n => exact ⟨n+1,Nat.succ_pos _,by simpa using p⟩
  have le := (measureReal_mono (μ := μ) cover).trans_lt small
  refine (h.toPreErgodic.prob_eq_zero_or_one
    (MeasurableSet.iInter (measurable h.measurable mf a)) (invariant T f a)).resolve_right ?_
  intro full
  simp [measureReal_def,full] at le

end CutOverlaps.Drift
