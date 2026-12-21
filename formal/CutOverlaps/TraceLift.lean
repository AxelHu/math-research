import CutOverlaps.GridAnalysis

/-! Pulling a complete letter trace back by a measure-preserving
map, in particular from the process to the product with an
independent sample that need not be used in the trace. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Grid
open Cells

variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] {π : Ω → Λ}
    (m : Measurable π)

theorem read_pair (X Y : Cells Λ) : (X.pair Y).read m = (X.read m).pair (Y.read m) :=
  Cells.ext (fun _ => rfl)

def Observations.lift (v : Observations Λ) (m : Measurable π) : Observations Ω where
  H := v.H.read m
  J := v.J.read m
  S := v.S.read m
  Y := v.Y.read m
  past := v.past.read m
  coarse := v.coarse.read m
  fine := v.fine.read m
  includes := read_refines m v.includes
  nested := read_refines m v.nested

variable {ν : Measure Ω} {μ : Measure Λ} [IsFiniteMeasure ν] {W : Cells Λ}
    {v : Observations Λ} {K d : ℝ} {N : ℕ}

theorem read_price (h : MeasurePreserving π ν μ) (X Y Z : Cells Λ) :
    entropy ν univ (X.read h.measurable) ((Y.read h.measurable).pair (Z.read h.measurable)) =
      entropy μ univ X (Y.pair Z) := by
  rw [←read_pair,read_entropy,h.map_eq]

def Trace.lift (t : Trace μ W v K d N) (h : MeasurePreserving π ν μ) :
    Trace ν (W.read h.measurable) (v.lift h.measurable) K d N where
  m := t.m
  history i := (t.history i).read h.measurable
  letter i := (t.letter i).read h.measurable
  lo i := (t.lo i).read h.measurable
  hi i := (t.hi i).read h.measurable
  start := by rw [t.start,read_pair]; rfl
  advance := fun i hi => by rw [t.advance i hi,read_pair]
  reads := read_refines h.measurable t.reads
  size := t.size
  profile := by
    intro i hi
    rw [read_price h,read_price h]
    exact t.profile i hi
  errors := by
    simp only [Observations.lift,read_price h]
    exact t.errors

end CutOverlaps.Grid
