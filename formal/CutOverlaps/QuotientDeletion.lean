import CutOverlaps.QuotientCosts

/-! Entropic Loomis--Whitney with a common transverse reading.
Each deletion loses at most the price of that coordinate given
all earlier coordinates. Works without conditioning on a fixed
transverse atom and includes the one-coordinate case. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
open Cells Finset
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : Set Ω} (mg : MeasurableSet G)

include mg

theorem cost_mono {P Q : Cells Ω} (ref : P.refines Q) :
    cost μ G Q ≤ cost μ G P := by
  have e : cost μ G (Q.pair P) = cost μ G P :=
    cost_same μ G fun x => Set.inter_eq_self_of_subset_right (ref x)
  rw [cost_pair] at e
  exact (le_add_of_nonneg_right (entropy_nonneg μ mg P Q)).trans_eq e

variable {I : Type*} (X Y : I → Cells Ω) (F : Cells Ω)

theorem deletion_sum (S : Finset I) (J : Cells Ω) (base : F.refines J)
    (reads : ∀ i ∈ S, F.refines (X i)) (transv : ∀ i ∈ S, (Y i).refines J)
    (others : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → (Y i).refines (X j)) :
    (∑ i ∈ S, entropy μ G (X i) (Y i)) ≤ cost μ G F - cost μ G J := by
  induction S using Finset.induction_on generalizing J with
  | empty =>
    rw [sum_empty]
    exact sub_nonneg.mpr (cost_mono μ mg base)
  | @insert i S hi ih =>
    have inS : ∀ j ∈ S, j ∈ insert i S := fun _ hj => mem_insert_of_mem hj
    have past : F.refines (J.pair (X i)) := base.pair (reads i (mem_insert_self _ _))
    have view (j) (hj : j ∈ S) : (Y j).refines (J.pair (X i)) :=
      (transv _ (inS _ hj)).pair (others _ (inS _ hj) _ (mem_insert_self _ _)
        (fun e => hi (e.symm ▸ hj)))
    have next := ih _ past (fun _ h => reads _ (inS _ h)) view
      (fun _ h _ k => others _ (inS _ h) _ (inS _ k))
    have first := entropy_mono μ mg (X i) (transv i (mem_insert_self _ _))
    rw [cost_pair] at next
    rw [sum_insert hi]
    linarith only [first,next]

variable [Fintype I]
theorem delete_bound (J : Cells Ω) (base : F.refines J)
    (reads : ∀ i, F.refines (X i)) (transv : ∀ i, (Y i).refines J)
    (others : ∀ i j, j ≠ i → (Y i).refines (X j))
    (recover : ∀ i, ((Y i).pair (X i)).refines F) :
    ((Fintype.card I:ℝ)-1)*cost μ G F + cost μ G J ≤ ∑ i, cost μ G (Y i) := by
  have lost := deletion_sum μ mg X Y F univ J base (fun i _ => reads i)
    (fun i _ => transv i) (fun i _ j _ => others i j)
  have each (i : I) : cost μ G F ≤ cost μ G (Y i) + entropy μ G (X i) (Y i) := by
    rw [←cost_pair]
    exact cost_mono μ mg (recover i)
  have all := sum_le_sum (s := univ) (fun i _ => each i)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib] at all
  linarith only [all,lost]

end CutOverlaps.Dictionary.Past.Quotient
