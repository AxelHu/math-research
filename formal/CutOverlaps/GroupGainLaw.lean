import CutOverlaps.GroupGainRange
import CutOverlaps.GroupGainSelector
import CutOverlaps.GroupGainPlan

/-! The symbolic experiment is exactly a product of the Mark arrays
and the hidden block arrays after screening. The retention probability
is independent of the common length of the three free blocks. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
open scoped ENNReal
namespace CutOverlaps.GroupGain
open Angles

private theorem atom_pair {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] (x : X × Y) :
    (μ.prod ν) {x} = μ {x.1} * ν {x.2} := by
  rw [← Measure.prod_prod,singleton_prod_singleton]

private theorem atom_array {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {n : ℕ} (x : Fin (n+1) → X) :
    copies μ (n+1) {x} = μ {x 0} * copies μ n {Fin.tail x} := by
  rw [Measure.pi_singleton,Measure.pi_singleton,Fin.prod_univ_succ]
  rfl

variable {U : Type*} [MeasurableSpace U] [MeasurableSingletonClass U] [Fintype U]
    [Nonempty U] (p : Process U) {b l n : ℕ} (W : Bool → Word U l)

abbrev trials (b n : ℕ) :=
  markedDraw ((marginal p b).prod (marginal p b)) (marginal p b) (selectorLaw p W) n

omit [Nonempty U] in
theorem trials_atom (hp : p.Positive) (w : Groups U b (n+1)) :
    trials p W b (n+1) {w} =
      ((marginal p b {(w.1 0).1.1} * marginal p b {(w.1 0).1.2}) *
        selectorLaw p W {(w.1 0).2}) * marginal p b {w.2 0} * trials p W b n {tail w} := by
  haveI := selector_prob p W hp
  unfold trials markedDraw
  rw [atom_pair,atom_pair _ _ (tail w),atom_array,atom_array,atom_pair,atom_pair]
  unfold tail
  dsimp only
  ac_rfl

theorem word_atom (hp : p.Positive) (w : Groups U b n) :
    onWords p _ (cuts b l n) {spell W n w} = (kept p W)^n * trials p W b n {w} := by
  haveI := selector_prob p W hp
  induction n with
  | zero =>
    have x : {w} = (univ : Set (Groups U b 0)) := eq_univ_of_forall fun _ =>
      Subsingleton.elim _ _
    haveI : Subsingleton (Word U (span (width b l) 0)) := by rw [span]; infer_instance
    have y : {spell W 0 w} = univ := eq_univ_of_forall fun _ => Subsingleton.elim _ _
    rw [x,y,pow_zero,one_mul,word_pieces,measure_univ,measure_univ]
  | succ n ih =>
    rw [group_weight,ih,trials_atom p W hp,pow_succ,
      ← recover_weight p W hp (w.1 0).2]
    ac_rfl

def retained (b n : ℕ) := range (spell (b := b) W n)

theorem screen (hp : p.Positive) (ne : W false ≠ W true) (b n : ℕ) :
    onWords p _ (cuts b l n) (retained W b n) = (kept p W)^n ∧
      MeasurePreserving (spell W n) (trials p W b n)
        (ProbabilityTheory.cond (onWords p _ (cuts b l n)) (retained W b n)) := by
  haveI := selector_prob p W hp
  exact condition_range _ _ _ (spell_injective ne) (pos_of_ne_zero (pow_ne_zero n (kept_pos p W hp).ne'))
    (ENNReal.pow_ne_top (kept_ne_top p W)) (word_atom p W hp)

end CutOverlaps.GroupGain
