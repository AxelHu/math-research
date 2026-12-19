import ConditionalPowers.OriginalOrthogonalLaw
import ConditionalPowers.OriginalOrthogonalReadout
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory ProbabilityTheory
namespace ConditionalPowers.OriginalProjectedPieces
open PhysicalBandDensity FibreMeasure
variable {J S X Z:Type*} [MeasurableSpace S] [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] [StandardBorelSpace Z]
def Law {Y:Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [mY:MeasurableSpace Y] [bY:BorelSpace Y]
    (I:J→Type*) [∀ j,Countable (I j)] (ν:Measure X) [IsFiniteMeasure ν] (G:X→Z) (A:S→Z)
    (w:∀ j,I j→Measure S) (d s:ℝ) (Q:Z→L[ℝ]Y):Prop:=
  let ρ:=ν.map G
  (∃ j,ρ.map Q=Measure.sum (fun i=>(w j i).map (Q∘A)) ∧ ∀ i,Regular ((w j i).map (Q∘A))) ∧
   ∀ᵐ y ∂ρ.map Q,exactLocal (condDistrib id Q ρ y) d ∧ exactLocal (condDistrib id (Q∘G) ν y) s
/-- Literal output in the projected plane, with its Euclidean Borel and
volume structures; the index records the same piece in both descriptions. -/
def PlaneLaw (I:J→Type*) [∀ j,Countable (I j)] (ν:Measure X) [IsFiniteMeasure ν] (G:X→Z) (A:S→Z)
    (w:∀ j,I j→Measure S) (d s:ℝ) (K:Submodule ℝ Z):Prop:=
  letI : MeasurableSpace K:=borel K
  letI : BorelSpace K:=⟨rfl⟩
  Law (Y:=K) (mY:=borel K) (bY:=⟨rfl⟩) I ν G A w d s K.orthogonalProjection
theorem pass {Y:Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (I:J→Type*) [∀ j,Countable (I j)] (ν:Measure X) [IsFiniteMeasure ν] (G:X→Z) (mG:Measurable G)
    (A:S→Z) (mA:Measurable A) (w:∀ j,I j→Measure S) (d s:ℝ) (Q:Z→L[ℝ]Y) (onto:Surjective Q)
    (law:Law I ν G A w d s Q):PlaneLaw I ν G A w d s Q.kerᗮ:=by
  let K:=Q.kerᗮ
  letI : MeasurableSpace K:=borel K
  letI : BorelSpace K:=⟨rfl⟩
  obtain ⟨L,eq⟩:=OriginalOrthogonalReadout.factor Q onto
  obtain ⟨⟨j,pieces,reg⟩,ed⟩:=law
  have p:=OriginalOrthogonalLaw.plane (U:=K) (mU:=borel K) (bU:=⟨rfl⟩) ν G mG Q (K.orthogonalProjection) L eq A mA (w j) d s pieces reg ed
  exact ⟨⟨j,p.1,p.2.1⟩,p.2.2⟩
#print axioms pass
end ConditionalPowers.OriginalProjectedPieces
