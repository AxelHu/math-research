import CutOverlaps.PacketGainRowSpan

/-! The coarse contribution is subtracted before bounding each
increment. Conditioning on an independent terminal report can only
raise the information attributed to the row. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells

section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {B J F U T V W Z : Cells Ω}

theorem free_after (known : B.refines F) (free : Separate μ B J) :
    cmi μ B J F = 0 :=
  le_antisymm ((cmi_report μ known).trans_eq free.zero) (cmi_nonneg μ _ _ _)

theorem split_info (known : U.refines T) (Y : Cells Ω) :
    cmi μ Y U (blank _) = cmi μ Y T (blank _) + cmi μ U Y T := by
  have split := cmi_chain μ Y T U (blank _)
  rw [pair_unit,Cells.pair_comm T,absorbed known,cmi_symm μ Y U T] at split
  exact split

theorem subtract_coarse (known : U.refines T) (fine : V.refines W)
    (free : Separate μ U Z) :
    cmi μ U V T ≤ cmi μ V U (blank _) - cmi μ W U (blank _) +
      entropy μ univ W (T.pair Z) := by
  have mono := cmi_weaken μ (Y := T) (((blank _).snd V).trans fine)
  have estimate := exchange μ U T W Z
  rw [free_after μ known free,zero_add] at estimate
  rw [split_info μ known V,split_info μ known W]
  linarith only [mono,estimate]

end

namespace Source
variable {K : Set unitInterval} (q : Source K)

def later (j l : ℕ) := Grid.moved (words q.A l) j

theorem row_test {j l : ℕ} {F V W Z : Cells (Path q.A)} (known : (words q.A j).refines F)
    (fine : V.refines W) (tail : Ahead Z) {a b : Cells (Path q.A)}
    (ha : Ahead a) (hb : Ahead b) :
    cmi q.paths (words q.A j) ((q.later j l).pair V) F ≤
      (j+l:ℕ) * (q.singleInfo b - q.singleInfo a) +
        (∑ i ∈ Finset.range (j+l), (q.forwardError V b i + q.inverseError W a i)) +
        entropy q.paths univ W ((F.pair (q.later j l)).pair (Grid.moved Z (j+l))) := by
  let T := F.pair (q.later j l)
  let U := words q.A (j+l)
  have determines : U.refines T := by
    have both := Chunk.split (A := q.A) j l
    exact ((both.trans (fst _ _)).trans known).pair (both.trans (snd _ _))
  have left : U.refines (words q.A j) := (Chunk.split j l).trans (fst _ _)
  have cheap : cmi q.paths (words q.A j) (q.later j l) F = 0 :=
    free_after q.paths known (fresh q.ν (ahead_words l) j)
  rw [cmi_chain,cheap,zero_add]
  have weakening := cmi_weaken q.paths (Y := V) ((T.snd U).trans left)
  exact weakening.trans ((subtract_coarse q.paths determines fine (fresh q.ν tail (j+l))).trans
    (add_le_add (q.prefix_span V W ha hb (j+l)) le_rfl))

end Source
end DistinctPressure.PacketGain
