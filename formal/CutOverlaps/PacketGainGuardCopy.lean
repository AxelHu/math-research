import CutOverlaps.PacketGainGuardPacked

/-! Every successful point has one distinguished copy. For a fixed
letter u, its successful occurrences are replicated once per letter.
Pair these with the distinguished copies, first along the past fibers
and then independently along the future fibers. -/

noncomputable section
open AnalyticOverlaps.Guard Finset
open scoped Classical
namespace DistinctPressure.PacketGain.Guarding

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
    {c : ℝ} (E : I → Prop) (sym : I → U) (u v : U) (p : I → I)

def token (E : I → Prop) (v : U) (i : I × U) := E i.1 ∧ i.2 = v

def slot (E : I → Prop) (sym : I → U) (u : U) (i : I × U) := E i.1 ∧ sym i.1 = u

def liftKey (p : I → I) (i : I × U) := p i.1

theorem token_count :
    aggregate (liftKey p) (layer (token E v) c) = aggregate p (layer E c) := by
  funext x
  rw [aggregate_apply, aggregate_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : E i <;> simp [token,layer,liftKey,h]

theorem slot_count (x : I) :
    aggregate (liftKey p) (layer (slot E sym u) c) x =
      (Fintype.card U:ℝ) * joint (layer E c) sym p u x := by
  unfold joint
  rw [aggregate_apply, aggregate_apply, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : E i <;> by_cases t : sym i = u <;> simp [slot,layer,liftKey,h,t]


end DistinctPressure.PacketGain.Guarding
