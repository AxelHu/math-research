import CutOverlaps.NarrowSteps

/-! The order of coordinate tests is fixed for the
round. Each new pair of tests may use the entire history. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Dictionary.Narrow
open Cells

variable {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (X : Cells Ω) {Y : Cells Ω}
    {P : Set Ω → Prop} {f : I → Ω → ℝ} {r : ℝ} {F : Bill Ω}


def Round (μ : Measure Ω) (X Y : Cells Ω) (P : Set Ω → Prop)
    (f : I → Ω → ℝ) (r : ℝ) (F : Bill Ω) :=
  ∀ K : Bill Ω, ∀ C, P C → fits f r C → ∀ i,
    (∀ Z ⊆ C, P Z → thin (f i) (r/2) Z → entropy μ Z X Y ≤ K Z) →
    entropy μ C X Y ≤ K C + F C

theorem steps (stable : Stable P f) (cuts : Cuts μ Y P f r F) :
    Round μ X Y P f r (F.times 2 (by norm_num)) :=
  fun K _ ok box i done => halve X stable cuts K ok box i done

variable {X} (step : Round μ X Y P f r F)
include step
omit [MeasurableSingletonClass Ω] [Finite Ω] [IsFiniteMeasure μ]

theorem round_part (K : Bill Ω) {C : Set Ω} (ok : P C) (box : fits f r C)
    (T : Finset I)
    (done : ∀ Z ⊆ C, P Z → (∀ i ∈ T, thin (f i) (r/2) Z) → entropy μ Z X Y ≤ K Z) :
    entropy μ C X Y ≤ K C + T.card*F C := by
  classical
  induction T using Finset.induction_on generalizing K with
  | empty =>
    simpa only [Finset.card_empty,Nat.cast_zero,zero_mul,add_zero] using
      done C Subset.rfl ok (by simp)
  | @insert i T hi ih =>
    have h := ih (K.plus F) (by
      intro Z sub good side
      refine step K _ good (box.mono sub) i ?_
      intro U u live target
      apply done U (u.trans sub) live
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|mem
      · exact target
      exact (side j mem).mono u)
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact h.trans_eq (by change K C + F C + T.card*F C = _; ring)

theorem full [Fintype I] (K : Bill Ω) {C : Set Ω} (ok : P C) (box : fits f r C)
    (done : ∀ Z ⊆ C, P Z → fits f (r/2) Z → entropy μ Z X Y ≤ K Z) :
    entropy μ C X Y ≤ K C + Fintype.card I*F C := by
  rw [←Finset.card_univ]
  exact round_part step K ok box Finset.univ fun Z sub good side =>
    done Z sub good fun i => side i (Finset.mem_univ i)

end CutOverlaps.Dictionary.Narrow
