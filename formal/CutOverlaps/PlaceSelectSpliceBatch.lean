import CutOverlaps.PlaceSelectSpliceSlotted
import CutOverlaps.ClockPacketPi
import CutOverlaps.PacketGainSlotsRow

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

open DistinctPressure.PacketGain

namespace Pack
variable (q : Pack A)

def roll (m : ℕ) : Measure (Word q.R m) := Measure.pi (fun _ => q.ν)

instance roll_prob (m : ℕ) : IsProbabilityMeasure (q.roll m) := by
  unfold roll
  infer_instance

theorem roll_map (m : ℕ) : MeasurePreserving (block 0 m) q.paths (q.roll m) :=
  ⟨measurable_block _ _,Clock.row_pi q.ν m⟩

theorem roll_weight (w : Word q.R m) :
    (q.roll m).real {w} = Line.Iid.weight q.ν w := by
  rw [← (q.roll_map m).measureReal_preimage (measurableSet_singleton _).nullMeasurableSet]
  exact Line.Iid.probability q.ν w

theorem row_last (w : Word q.R (m+1)) :
    q.row w = q.row (fun i : Fin m => w i.castSucc) ++ q.word (w (Fin.last m)) := by
  simp only [row,List.ofFn_succ',List.concat_eq_append,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]

end Pack

namespace Shield
open DistinctPressure DistinctPressure.PacketGain Defect Line

variable {S : Deck A}

namespace Slotted
open DistinctPressure.PacketGain.SlotLaw (slice first_index last_index)

theorem weight_rows (S : Deck A) (v : Word S.A (m*n)) :
    (∏ i : Fin m, Iid.weight S.ν (slice v i)) = Iid.weight S.ν v := by
  have all := finProdFinEquiv.prod_comp (fun i : Fin (m*n) => S.ν.real {v i})
  rw [Fintype.prod_prod_type] at all
  exact all

variable (Q : Slotted S)

def batch (m : ℕ) : Word Q.T m × Word S.A (m*Q.slots) ≃ Word Q.q.R m where
  toFun z i := Q.build (z.1 i,slice z.2 i)
  invFun v :=
    (fun i => (Q.build.symm (v i)).1,fun j =>
      (Q.build.symm (v (finProdFinEquiv.symm j).1)).2 (finProdFinEquiv.symm j).2)
  left_inv z := by
    apply Prod.ext
    · funext i
      simp only [Equiv.symm_apply_apply]
    funext k
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    simp only [Equiv.symm_apply_apply,slice]
  right_inv v := by
    funext i
    apply Q.build.symm.injective
    rw [Equiv.symm_apply_apply]
    apply Prod.ext
    · rfl
    funext j
    simp only [slice,Equiv.symm_apply_apply]

theorem batch_weight (x : Word Q.T m) (v : Word S.A (m*Q.slots)) :
    (Q.q.roll m).real {Q.batch m (x,v)} = (∏ i, Q.mass (x i)) * Iid.weight S.ν v := by
  rw [Pack.roll_weight]
  change (∏ i, Q.q.ν.real {Q.build (x i,slice v i)}) = _
  simp only [Q.weight,Finset.prod_mul_distrib,weight_rows S]

theorem batch_placed (x : Word Q.T m) :
    S.Placed (fun v => Q.q.row (Q.batch m (x,v))) := by
  induction m with
  | zero =>
    have empty : ∀ v : Word S.A (0*Q.slots), Q.q.row (Q.batch 0 (x,v)) = [] :=
      fun _ => rfl
    simp only [empty]
    rw [Nat.zero_mul]
    exact Deck.Placed.closed _
  | succ m ih =>
    have left := ih (fun i => x i.castSucc)
    have both := Deck.Placed.join (Nat.succ_mul m Q.slots).symm left (Q.placed (x (Fin.last m)))
    simpa only [Pack.row_last,batch,Equiv.coe_fn_mk,slice,first_index,last_index] using both

end Slotted
end Shield

end CutOverlaps.History.Sets
