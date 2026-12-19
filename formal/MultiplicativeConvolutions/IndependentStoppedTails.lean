import MultiplicativeConvolutions.StoppedCylinders
import Mathlib.MeasureTheory.Constructions.Pi

/-! On a cylinder of prefixes, all stopped tails are jointly fresh.
This is equality of measures on arbitrary measurable multidimensional
tail events, not merely agreement on one-dimensional cylinder events. -/
noncomputable section
namespace MultiplicativeConvolutions.IndependentStoppedTails
open Set MeasureTheory MeasureTheory.Measure Finset
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.StoppedCylinders
open scoped ENNReal

variable {I : Type*} [Fintype I] {m : ℕ}

theorem measurable_keyTail (n : ℕ) : Measurable (keyTail n : (ℕ→Fin m)→(ℕ→Fin m)) :=
  measurable_pi_lambda _ (fun i=>measurable_pi_apply (n+i))

theorem measurable_cell {n : ℕ} (w : Fin n→Fin m) : MeasurableSet (cell w) :=
  measurable_image_prependWord _ MeasurableSet.univ

theorem tail_map_restrict_cell (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    {n : ℕ} (w : Fin n→Fin m) :
    ((law μ).restrict (cell w)).map (keyTail n)=law μ (cell w) • law μ := by
  ext A hA
  rw [Measure.map_apply (measurable_keyTail n) hA,
    Measure.restrict_apply ((measurable_keyTail n) hA),Set.inter_comm,
    stopped_cell_tail_mass μ w hA,Measure.smul_apply,smul_eq_mul]

theorem dependent_joint_tails (μ : I→Measure (Fin m)) [∀ i,IsProbabilityMeasure (μ i)]
    (n : I→ℕ) (w : ∀ i,Fin (n i)→Fin m) :
    (((Measure.pi (fun i=>law (μ i))).restrict (Set.univ.pi (fun i=>cell (w i))))).map
      (fun x i=>keyTail (n i) (x i)) =
        (Measure.pi (fun i=>law (μ i))) (Set.univ.pi (fun i=>cell (w i))) •
          Measure.pi (fun i=>law (μ i)) := by
  rw [Measure.restrict_pi_pi,Measure.pi_map_pi (fun i=>(measurable_keyTail (n i)).aemeasurable)]
  have H : (fun i=>((law (μ i)).restrict (cell (w i))).map (keyTail (n i))) =
      (fun i=>law (μ i) (cell (w i)) • law (μ i)) :=
    funext fun i=>tail_map_restrict_cell (μ i) (w i)
  rw [H,Measure.pi_pi]
  haveI (i : I) : IsFiniteMeasure (law (μ i) (cell (w i)) • law (μ i)) := by
    constructor
    rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact measure_lt_top _ _
  apply Measure.pi_eq
  intro A hA
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _=>by rw [Measure.smul_apply,smul_eq_mul]

theorem joint_event_mass (μ : I→Measure (Fin m)) [∀ i,IsProbabilityMeasure (μ i)]
    (n : I→ℕ) (w : ∀ i,Fin (n i)→Fin m) {A : Set (I→ℕ→Fin m)} (hA : MeasurableSet A) :
    let P := Measure.pi (fun i=>law (μ i))
    let C := Set.univ.pi (fun i=>cell (w i))
    let T := fun (x : I→ℕ→Fin m) i=>keyTail (n i) (x i)
    P (C∩T ⁻¹' A)=P C*P A := by
  let P := Measure.pi (fun i=>law (μ i))
  let C := Set.univ.pi (fun i=>cell (w i))
  let T := fun (x : I→ℕ→Fin m) i=>keyTail (n i) (x i)
  change P (C∩T ⁻¹' A)=P C*P A
  have hT : Measurable T := measurable_pi_lambda _ fun i=>(measurable_keyTail (n i)).comp (measurable_pi_apply i)
  have H : (P.restrict C).map T=P C • P := dependent_joint_tails μ n w
  have e := congrArg (fun N : Measure (I→ℕ→Fin m)=>N A) H
  change ((P.restrict C).map T) A=(P C • P) A at e
  rw [Measure.map_apply hT hA,Measure.restrict_apply (hT hA),Set.inter_comm,
    Measure.smul_apply,smul_eq_mul] at e
  exact e

end MultiplicativeConvolutions.IndependentStoppedTails
