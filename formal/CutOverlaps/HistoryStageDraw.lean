import CutOverlaps.HistoryStageSlot
import CutOverlaps.PacketGainReuseSample
import Mathlib.Probability.UniformOn

/-! Realizations with one and three independent marker indices.
The clock, bridge and separated record are read from Z, with
their arbitrary prescribed joint law. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Cylinder
open DistinctPressure Pressure Pressure.Interval PacketGain
open Phase (period period_pos)
local notation "seg" => Icc (0:ℝ) 1
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {l m b E H F s : ℕ}
    {B : Fin s → Piece G} {a : Piece G} {J T X V : Type}
variable {Z : Type} [MeasurableSpace Z] [MeasurableSingletonClass Z] [Fintype Z] [Nonempty Z]
open ProbabilityTheory

abbrev coin (s : ℕ) : Measure (Fin s) := uniformOn univ

abbrev Tickets (s : ℕ) := Fin s × Fin s × Fin s

abbrev ticket (s : ℕ) : Measure (Tickets s) := (coin s).prod ((coin s).prod (coin s))

def outer (a : Piece G) (B : Fin s → Piece G) (A : Z → Piece G) (j : Fin s) (z : Z) :=
  ((A z).join a).join (B j)

def onePacket (ν : Measure Z) [IsProbabilityMeasure ν] (a : Piece G)
    (B : Fin s → Piece G) [NeZero s] (A : Z → Piece G) : OneSegment G where
  E := Fin s × Z
  ν := (coin s).prod ν
  length e := (outer a B A e.1 e.2).length
  outer e := (outer a B A e.1 e.2).value
  k := a.length
  d := a.value

def three (ν : Measure Z) [IsProbabilityMeasure ν] (a : Piece G)
    (B : Fin s → Piece G) [NeZero s] (A L M : Z → Piece G) : ThreeSegment G where
  E := Tickets s × Z
  ν := (ticket s).prod ν
  outer e := outer a B A e.1.1 e.2
  bridge e := ((L e.2).join (strip a (B e.1.2.1) (M e.2))).join (a.join (B e.1.2.2))
  k := a.length
  d := a.value

end CutOverlaps.History.Cylinder
