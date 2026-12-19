import ConditionalPowers.OriginalRegularCoordinate
import ConditionalPowers.OriginalOrthogonalReadout
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Function
namespace ConditionalPowers.OriginalPlaneRegular
open PhysicalBandDensity
variable {Z:Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
def Single {Y:Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [mY:MeasurableSpace Y] [bY:BorelSpace Y]
    (ρ:Measure Z) (Q:Z→L[ℝ]Y):Prop:=Regular (ρ.map Q)
def onPlane (ρ:Measure Z) (K:Submodule ℝ Z):Prop:=
  letI : MeasurableSpace K:=borel K
  letI : BorelSpace K:=⟨rfl⟩
  Single (Y:=K) (mY:=borel K) (bY:=⟨rfl⟩) ρ K.orthogonalProjection
omit [FiniteDimensional ℝ Z] in
theorem coord {U Y:Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [mU:MeasurableSpace U] [bU:BorelSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ:Measure Z) (Q:Z→L[ℝ]Y) (P:Z→L[ℝ]U) (L:U≃L[ℝ]Y) (eq:Q=L.toContinuousLinearMap.comp P) (h:Single ρ Q):Single ρ P:=by
  have reg:=OriginalRegularCoordinate.linear L.symm (ρ.map Q) h
  rw [Measure.map_map L.symm.continuous.measurable Q.continuous.measurable] at reg
  have obs:(L.symm ∘ Q)=P:=by funext z;rw [eq];exact L.symm_apply_apply _
  rwa [obs] at reg
theorem pass {Y:Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ:Measure Z) (Q:Z→L[ℝ]Y) (sur:Surjective Q) (h:Single ρ Q):onPlane ρ Q.kerᗮ:=by
  let K:=Q.kerᗮ
  letI : MeasurableSpace K:=borel K
  letI : BorelSpace K:=⟨rfl⟩
  obtain ⟨L,eq⟩:=OriginalOrthogonalReadout.factor Q sur
  exact coord (U:=K) (mU:=borel K) (bU:=⟨rfl⟩) ρ Q _ L eq h
#print axioms pass
end ConditionalPowers.OriginalPlaneRegular
