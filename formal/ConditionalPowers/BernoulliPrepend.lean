import ConditionalPowers.ClockFreshTail
import ConditionalPowers.CylinderGain
import Mathlib.Tactic
noncomputable section
open MeasureTheory Measure Set
open scoped ENNReal
namespace ConditionalPowers.BernoulliPrepend
open OrdinaryStop TransferStops ProductClockStop
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]

def curry (x : ClockFreshTail.Addr A) : Addr A := fun i j=>x (i,j)

omit [Fintype I] [DecidableEq I] [∀ i,Fintype (A i)] [∀ i,MeasurableSingletonClass (A i)] in
theorem measurable_curry : Measurable (curry (A:=A)) := measurable_pi_lambda _ fun i=>
  measurable_pi_lambda _ fun j=>measurable_pi_apply (i,j)

def addressLaw (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)] : Measure (Addr A) :=
  (infinitePi (fun q : I×ℕ=>p q.1)).map curry
instance (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)] : IsProbabilityMeasure (addressLaw p) :=
  Measure.isProbabilityMeasure_map measurable_curry.aemeasurable

def prepend (n : I→ℕ) (z : Addr A) (x : Addr A) : Addr A := fun i j=>
  if j<n i then z i j else x i (j-n i)

omit [Fintype I] [DecidableEq I] [∀ i,Fintype (A i)] [∀ i,MeasurableSingletonClass (A i)] in
theorem measurable_prepend (n : I→ℕ) (z : Addr A) : Measurable (prepend n z) := by
  apply measurable_pi_lambda;intro i
  apply measurable_pi_lambda;intro j
  by_cases h : j<n i
  · simpa only [prepend,if_pos h] using (measurable_const : Measurable (fun _ : Addr A=>z i j))
  · simpa only [prepend,if_neg h] using ((measurable_pi_apply (j-n i)).comp (measurable_pi_apply i) :
        Measurable (fun x : Addr A=>x i (j-n i)))

/-- Conditioning on a genuinely realized stopping word is not an additional
law assumption: the complete previously unread addresses have their original
independent Bernoulli product law. This also covers zero-probability fibres. -/
theorem stopped_law (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (s : I→ℝ) (N : I→ℕ) (hN : ∀ i x,s i≤elapsed (d i) x (N i))
    (pad : ∀ i,A i) (z : Addr A) :
    let W := read d s N hN pad
    let C := W ⁻¹' {W z}
    let n := fun i=>(W z i).1.val
    (addressLaw p).restrict C = (addressLaw p C) • (addressLaw p).map (prepend n z) := by
  classical
  intro W C n
  let μ := infinitePi (fun q : I×ℕ=>p q.1)
  let a : ClockFreshTail.Addr A := fun q=>z q.1 q.2
  have hC : MeasurableSet C := (measurable_read _ _ _ _ _) (measurableSet_singleton _)
  have law : (μ.restrict (curry ⁻¹' C)).map (ClockFreshTail.tail n) = μ (curry ⁻¹' C) • μ :=
    ClockFreshTail.fresh_tail_on_actual_stops p d s N hN pad a
  have eq : ∀ᵐ x ∂μ.restrict (curry ⁻¹' C),
      ((prepend n z ∘ curry) ∘ ClockFreshTail.tail n) x = curry x := by
    filter_upwards [ae_restrict_mem (measurable_curry hC)] with x hx
    change W (curry x) = W z at hx
    funext i j
    change (if j<n i then z i j else x (i,n i+(j-n i))) = x (i,j)
    by_cases hj : j<n i
    · rw [if_pos hj]
      have hy : curry x i ∈ stoppedWord (d i) (s i) (N i) (hN i) (pad i) ⁻¹'
          {stoppedWord (d i) (s i) (N i) (hN i) (pad i) (z i)} := congrFun hx i
      rw [stop_fiber] at hy
      exact (hy ⟨j,hj⟩).symm
    · rw [if_neg hj, Nat.add_sub_of_le (Nat.le_of_not_gt hj)]
  rw [addressLaw,Measure.restrict_map measurable_curry hC,Measure.map_apply measurable_curry hC,
    ←Measure.map_congr eq,←Measure.map_map ((measurable_prepend n z).comp measurable_curry)
      (ClockFreshTail.tail_measurable n),law,Measure.map_smul,Measure.map_map (measurable_prepend n z) measurable_curry]

#print axioms stopped_law
end ConditionalPowers.BernoulliPrepend
