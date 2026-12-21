import CutOverlaps.PathChart
import CutOverlaps.CoarseGrid
import CutOverlaps.AutomaticRecovery
import CutOverlaps.StationaryReports

/-! Only the short continuation and the coordinate tests are
chosen. The coding supplies all grid readings and the finite
tail used for coarse recovery. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Phase
open Cells Components Grid

universe uX

variable {A ι I X : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] [MetricSpace X] {f : A → Action X}
    {p : Process A} {ν : ι → Measure (Future A)} {ε η C K β θ : ℝ} {b N : ℕ}
    {e : Ends p ν ε η} {F V : Cells (Path A)} {s : Presentation f I}

structure Trial (s : Presentation f I) (θ : ℝ) (e : Ends p ν ε η) (b N : ℕ)
    (F V : Cells (Path A)) (C β : ℝ) where
  j : ι
  a : Selection e j b N β
  n : ℕ
  len : a.m ≤ n
  size : ((b+n:ℕ):ℝ) ≤ C*N
  mark : Set (Path A)
  measurable : MeasurableSet mark
  charts : Charts.{uX,_,_} a F V
    (((continuation A b n).pair (s.coding.cell θ (fine N))).pair (Cells.flag mark measurable))

theorem fst_blank {Ω : Type*} [MeasurableSpace Ω] (P : Cells Ω) :
    (P.read (π := (Prod.fst : Ω × Unit → Ω)) measurable_fst).pair
      ((blank Ω).read measurable_fst) = P.read measurable_fst := by
  rw [←read_pair,Cells.pair_comm P,pair_unit]

theorem fst_flag {Ω : Type*} [MeasurableSpace Ω] {B : Set Ω} (mB : MeasurableSet B) :
    (Cells.flag B mB).read (π := (Prod.fst : Ω × Unit → Ω)) measurable_fst =
      Cells.flag (Prod.fst ⁻¹' B) (measurable_fst mB) := by
  classical
  apply Cells.ext
  intro x
  by_cases hx : x.1 ∈ B <;> simp [Cells.read,Cells.flag,hx]

def Trial.stationary [CompactSpace X] (t : Trial.{uX,_,_,_,_} s θ e b N F V C β)
    (big : 2 ≤ N) (accurate : Accurate f b F (tolerance (magnitude N / 2)))
    (le : C ≤ K)
    (recovers : ∀ i : ℕ, (i:ℝ) ≤ K*N →
      Nonempty (Recovery (s.coding.scales θ) p N i (count I) K)) :
    StationaryTrial.{uX,0,_,_} (s.coding.scales θ) e b N F V K β (count I) := by
  have size := t.size.trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))
  refine {
    j := t.j
    a := t.a
    n := t.n
    len := t.len
    size := size
    Y := s.tail θ b N
    after := s.tail_later θ b N
    rough := s.rough θ _ big accurate
    recovery := fun i hi => recovers i ((Nat.cast_le.mpr hi.le).trans size)
    S := Unit
    aux := Measure.dirac ()
    flag := Cells.flag (Prod.fst ⁻¹' t.mark) (measurable_fst t.measurable)
    binary := flag_size _
    pieces := ?_ }
  rw [fst_blank,←fst_flag t.measurable]
  exact t.charts.pieces (Measure.dirac ())

end CutOverlaps.Phase
