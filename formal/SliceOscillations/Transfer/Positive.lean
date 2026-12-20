import SliceOscillations.Averages.Transfer

/-! Transfer operators can preserve integrals without preserving constants.
The reference measure is allowed to be infinite. The running maximum
for a signed input uses threshold zero. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Transfer.Positive

open Set Function Filter Topology Metric MeasureTheory Measure
open scoped NNReal ENNReal

open Averages.Forward Averages.Envelope

variable {X : Type*} [MeasurableSpace X]

abbrev Family (X : Type*) := ℕ → (X → ℝ) →ₗ[ℝ] (X → ℝ)

structure Conservative (μ : Measure X) (S : Family X) : Prop where
  initial : ∀ g, S 0 g = g
  next : ∀ n g, S 1 (S n g) = S (n+1) g
  mono : ∀ n, Monotone (S n)
  measurable : ∀ n {g}, Measurable g → Measurable (S n g)
  maps : ∀ n {g}, Measurable g → Integrable g μ → Integrable (S n g) μ
  mass : ∀ {g}, Measurable g → Integrable g μ → ∫ x, S 1 g x ∂μ = ∫ x, g x ∂μ

variable {μ : Measure X} {S : Family X} {g : X → ℝ}

def track (S : Family X) (g : X → ℝ) (n : ℕ) := S n g

omit [MeasurableSpace X] in
theorem totals (S : Family X) (g : X → ℝ) (k : ℕ) :
    partialSum (track S g) 0 k = ∑ j ∈ Finset.range k, S j g := by
  ext x
  simp [partialSum,track,Finset.sum_apply]

theorem recurrence (s : Conservative μ S) (g : X → ℝ) (k : ℕ) :
    partialSum (track S g) 0 (k+1) = g + S 1 (partialSum (track S g) 0 k) := by
  rw [totals,totals,Finset.sum_range_succ',_root_.map_sum,s.initial,add_comm]
  exact congrArg (g + ·) (Finset.sum_congr rfl fun j _ => (s.next j g).symm)

theorem measurable (s : Conservative μ S) (mg : Measurable g) (N : ℕ) :
    Measurable (peak (track S g) 0 N) := by
  induction N with
  | zero => exact measurable_const
  | succ n ih =>
    refine ih.max ?_
    unfold partialSum
    exact Finset.measurable_sum _ fun j _ => (s.measurable j mg).add measurable_const

theorem integrable (s : Conservative μ S) (mg : Measurable g) (ig : Integrable g μ) (N : ℕ) :
    Integrable (peak (track S g) 0 N) μ := by
  induction N with
  | zero => exact integrable_zero _ _ _
  | succ n ih =>
    refine ih.sup ?_
    rw [totals]
    exact integrable_finset_sum' _ fun j _ => s.maps j mg ig

theorem comparison (s : Conservative μ S) (g : X → ℝ) (N : ℕ) :
    peak (track S g) 0 N ≤
      (event (track S g) 0 N).indicator g + S 1 (peak (track S g) 0 N) := by
  intro x
  rw [Pi.add_apply]
  by_cases e : x ∈ event (track S g) 0 N
  · obtain ⟨k,hk,eq⟩ := attain e
    rw [Set.indicator_of_mem e,eq,recurrence s,Pi.add_apply]
    exact add_le_add_right (s.mono 1 (show partialSum (track S g) 0 k ≤ peak (track S g) 0 N
      from fun z => contains hk.le z) x) _
  rw [Set.indicator_of_notMem e,zero_add]
  have p : (0 : X → ℝ) ≤ peak (track S g) 0 N := fun z => nonneg _ _ _ z
  have a := s.mono 1 p
  rw [map_zero] at a
  exact (le_of_not_gt e).trans (a x)

theorem hopf (s : Conservative μ S) (mg : Measurable g) (ig : Integrable g μ) (N : ℕ) :
    0 ≤ ∫ x in event (track S g) 0 N, g x ∂μ := by
  have m := measurable s mg N
  have i := integrable s mg ig N
  have e : MeasurableSet (event (track S g) 0 N) := measurableSet_lt measurable_const m
  have a := integral_mono i ((ig.indicator e).add (s.maps 1 m i)) (comparison s g N)
  simp only [Pi.add_apply] at a
  rw [integral_add (ig.indicator e) (s.maps 1 m i),integral_indicator e,s.mass m i] at a
  linarith

end SliceOscillations.Transfer.Positive
