import CutOverlaps.ClockPacketTests
import CutOverlaps.PacketGainChain

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

variable {A E : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] {l : ℕ}
    (R : Word A l → E)

def remaining (k : ℕ) :=
  label (fun w : Word A l => (R w,fun j : {j : Fin l // k ≤ j.val} => w j.val))

theorem remaining_all : remaining R 0 = label id := by
  apply Cells.ext
  intro x
  ext y
  change (R y,_) = (R x,_) ↔ y = x
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  funext i
  exact congrFun (congrArg Prod.snd h) ⟨i,Nat.zero_le _⟩

theorem remaining_last : remaining R l = label R := by
  apply Cells.ext
  intro x
  ext y
  change (R y,_) = (R x,_) ↔ R y = R x
  refine ⟨congrArg Prod.fst,fun h => Prod.ext h ?_⟩
  funext j
  exact False.elim (j.val.isLt.not_ge j.property)

theorem remaining_next (i : Fin l) :
    remaining R (i.val+1) = label (fun w => (R w,tail i w)) := by
  rfl

theorem remaining_step (i : Fin l) : remaining R i.val =
    (remaining R (i.val+1)).pair (label (fun w => w i)) := by
  apply Cells.ext
  intro x
  ext y
  change (R y,_) = (R x,_) ↔ (R y,_) = (R x,_) ∧ y i = x i
  constructor
  · intro h
    have first : R y = R x := congrArg Prod.fst h
    refine ⟨Prod.ext first ?_,congrFun (congrArg Prod.snd h) ⟨i,le_rfl⟩⟩
    funext j
    exact congrFun (congrArg Prod.snd h) ⟨j.val,Nat.le_of_succ_le j.property⟩
  rintro ⟨h,eq⟩
  have first : R y = R x := congrArg Prod.fst h
  refine Prod.ext first ?_
  funext j
  obtain ⟨j,hj⟩ := j
  rcases hj.eq_or_lt with same|lt
  · have e : i = j := Fin.ext same
    subst j
    exact eq
  exact congrFun (congrArg Prod.snd h) ⟨j,lt⟩

theorem right_chain (μ : Measure (Word A l)) [IsProbabilityMeasure μ] :
    ∑ i : Fin l, entropy μ univ (label (fun w => w i)) (label (fun w => (R w,tail i w))) =
      price μ id - price μ R := by
  let H (j : ℕ) := entropy μ univ (remaining R j) (blank _)
  have each (i : Fin l) : entropy μ univ (label (fun w => w i))
      (label (fun w => (R w,tail i w))) = H i.val - H (i.val+1) := by
    unfold H
    rw [remaining_step R i,←remaining_next,Shared.chain,pair_unit]
    ring
  simp_rw [each]
  have e := Finset.sum_range_sub' H l
  rw [←Fin.sum_univ_eq_sum_range] at e
  unfold H at e
  rw [remaining_all,remaining_last] at e
  exact e

end DistinctPressure.PacketGain.Clock
