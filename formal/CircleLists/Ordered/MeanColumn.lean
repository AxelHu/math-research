import CircleLists.Ordered.Translated

/-! Apply the integral Gram minorant at every angle and identify both averaged amplitudes explicitly. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z W C Ω : Type*} [MeasurableSpace W] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure W}
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Z → W → ℂ)
variable {L : Ω → List (Mask Z W C)}

def column (L : Ω → List (Mask Z W C)) (w : W) (z : Z) :=
  f z w * symbol μ L z w

def pairColumn (L : Ω → List (Mask Z W C)) (w : W) :=
  Matrix.of fun z y => f z w * conj (f y w) * pairSymbol μ L z y w

omit [MeasurableSpace W] [IsProbabilityMeasure μ] in
theorem column_mean (L : Ω → List (Mask Z W C)) (w : W) :
    column μ f L w = mean μ (fun ω => vector f (L ω) w) := by
  funext z
  exact (integral_const_mul _ _).symm

omit [MeasurableSpace W] [IsProbabilityMeasure μ] in
theorem pairColumn_avg (L : Ω → List (Mask Z W C)) (w : W) :
    pairColumn μ f L w = avg μ (fun ω => pair f (L ω) w) := by
  ext z y
  exact (integral_const_mul _ _).symm

theorem column_le [Fintype Z] (h : Admissible L) (w : W) :
    square (column μ f L w) ≤ pairColumn μ f L w := by
  rw [column_mean,pairColumn_avg]
  apply jensen
  · exact fun z => (h.factor_int μ z w).const_mul _
  · exact fun z y => (h.pair_int μ z y w).const_mul _
  · intro ω
    exact pointwise f (L ω) w (h.nestedLists ω)

end Average

end CircleLists.Ordered
