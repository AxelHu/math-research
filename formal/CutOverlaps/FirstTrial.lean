import CutOverlaps.FirstRough
import CutOverlaps.FirstRecovery

/-! The first refinement needs a single observation and a
single flag, common to all tests at the given word length.
The exponent of the fine reading can depend on the length. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.First
open Cells Components Grid Phase

universe uX

variable {A ι I X : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] [MetricSpace X] {f : A → Action X}
    {p : Process A} {ν : ι → Measure (Future A)} {ε η C K β θ : ℝ} {n B D : ℕ}
    {e : Ends p ν ε η} {F V : Cells (Path A)} {s : Presentation f I}

structure Trial (s : Presentation f I) (θ : ℝ) (e : Ends p ν ε η) (n : ℕ)
    (F V : Cells (Path A)) (C β : ℝ) where
  j : ι
  a : Selection e j n n β
  m : ℕ
  len : a.m ≤ m
  size : ((n+m:ℕ):ℝ) ≤ C*n
  q : ℕ
  high : n ≤ q
  mark : Set (Path A)
  measurable : MeasurableSet mark
  charts : Charts.{uX,_,_} a F V
    (((continuation A n m).pair (s.coding.cell θ (2^q))).pair (Cells.flag mark measurable))

def Trial.stationary [CompactSpace X] (t : Trial.{uX,_,_,_,_} s θ e n F V C β)
    (a : Schedule n B t.q) (fits : Fits a D K)
    (d : s.coding.Distortion D) (good : s.coding.Good p.law θ)
    (accurate : Accurate f n F (period (B*n+1))) (le : C ≤ K)
    (large : 2*Fintype.card I ≤ K) :
    StationaryTrial.{uX,0,_,_} (a.scales (s.coding.scales θ)) e n n F V K β (count I) := by
  have size := t.size.trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))
  refine {
    j := t.j
    a := t.a
    n := t.m
    len := t.len
    size := size
    Y := First.tail s θ n (B*n)
    after := First.tail_later s θ n (B*n)
    rough := ?_
    recovery := fun i hi => ⟨First.recovery d good fits large ((Nat.cast_le.mpr hi.le).trans size)⟩
    S := Unit
    aux := Measure.dirac ()
    flag := Cells.flag (Prod.fst ⁻¹' t.mark) (measurable_fst t.measurable)
    binary := flag_size _
    pieces := ?_ }
  · rw [a.at_mid]
    exact First.rough s θ _ accurate
  rw [a.at_fine,fst_blank,←fst_flag t.measurable]
  exact t.charts.pieces (Measure.dirac ())

end CutOverlaps.First
