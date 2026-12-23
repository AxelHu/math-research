import CutOverlaps.PacketGainRowInfo
import CutOverlaps.PacketGainSource

/-! Expansion in record order with a separate decoding error for
each forward and inverse comparison. Equality of fresh-tail laws
leaves coefficient one in front of both endpoint informations. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells

theorem exchange {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (U D Y F : Cells Ω) :
    cmi μ U Y D ≤ cmi μ U F D + entropy μ univ Y (D.pair F) :=
  (cmi_add μ U Y F D).trans (add_le_add le_rfl
    ((cmi_symm μ U Y _).trans_le (cmi_le_entropy μ Y U _)))

namespace Source
variable {K : Set unitInterval} (q : Source K)

def singleInfo (Y : Cells (Path q.A)) := cmi q.paths (words q.A 1) Y (blank _)

def forwardError (V : Cells (Path q.A)) (a : Cells (Path q.A)) (i : ℕ) :=
  entropy q.paths univ V ((words q.A i).pair (Grid.moved a i))

def inverseError (W : Cells (Path q.A)) (a : Cells (Path q.A)) (i : ℕ) :=
  entropy q.paths univ (Grid.moved a i) ((words q.A i).pair W)

theorem prefix_span (V W : Cells (Path q.A)) {a b : Cells (Path q.A)}
    (ha : Ahead a) (hb : Ahead b) (m : ℕ) :
    rowGain q.ν V m - rowGain q.ν W m ≤ m * (q.singleInfo b - q.singleInfo a) +
      ∑ i ∈ Finset.range m, (q.forwardError V b i + q.inverseError W a i) := by
  induction m with
  | zero => simp only [row_zero,Nat.cast_zero,zero_mul,Finset.range_zero,Finset.sum_empty,
      zero_add,sub_zero,le_refl]
  | succ i ih =>
    let U := Grid.moved (words q.A 1) i
    let D := words q.A i
    have fresh' {t : Cells (Path q.A)} (ht : Ahead t) : cmi q.paths U (Grid.moved t i) D = q.singleInfo t :=
      fresh_info q.ν (ahead_words 1) ht i
    have upper : cmi q.paths U V D ≤ q.singleInfo b + q.forwardError V b i :=
      (exchange q.paths U D V (Grid.moved b i)).trans_eq
        (congrArg (· + q.forwardError V b i) (fresh' hb))
    have lower : q.singleInfo a ≤ cmi q.paths U W D + q.inverseError W a i :=
      (fresh' ha).symm.trans_le (exchange q.paths U D (Grid.moved a i) W)
    rw [row_add,row_add q.ν W,Finset.sum_range_succ,Nat.cast_succ]
    linarith only [ih,upper,lower]

end Source
end DistinctPressure.PacketGain
