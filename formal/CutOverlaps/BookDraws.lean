import CutOverlaps.LagLimit
import Mathlib.MeasureTheory.Constructions.Pi

/-! The entropy of a finite law and of the sum of
independent draws. Repeated values in the enumeration are
allowed. Entropy is always taken after evaluating the draw. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Dictionary
open Cells

structure Law (E : Type*) where
  size : ℕ
  mass : Measure (Fin size)
  prob : IsProbabilityMeasure mass
  full : ∀ x, 0 < mass {x}
  value : Fin size → E

variable {E X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]

instance Law.isProbability (p : Law E) : IsProbabilityMeasure p.mass := p.prob

def label (f : X → E) : Cells X :=
  byLabel f (fun _ => (Set.to_countable _).measurableSet) (Set.finite_range _)

def price (μ : Measure X) [IsFiniteMeasure μ] (f : X → E) :=
  entropy μ univ (label f) (blank X)

def Law.information (p : Law E) := price p.mass p.value

variable [AddCommMonoid E] {m : ℕ}

abbrev Samples (d : Fin m → Law E) := ∀ i, Fin (d i).size

def aggregate (d : Fin m → Law E) (x : Samples d) :=
  ∑ i, (d i).value (x i)

def sumEntropy (d : Fin m → Law E) :=
  price (Measure.pi fun i => (d i).mass) (aggregate d)

end CutOverlaps.Dictionary
