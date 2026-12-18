import ConditionalPowers.ClockHaarMass
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! A canonical right Haar reference exists on the genuine closed joint
group. It is the inversion of Mathlib's left Haar measure, not an
unjustified two-sided invariant reference. -/
noncomputable section
namespace ConditionalPowers.ClockCanonicalHaar
open MeasureTheory Measure Set
open ClockHaarMass ClockReachable JointClockSemigroup ClockDensityNormalization
open scoped ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I] {A G : I→Type*}
variable [∀ i,Fintype (A i)] [∀ i,Group (G i)] [∀ i,TopologicalSpace (G i)]
variable [∀ i,IsTopologicalGroup (G i)] [∀ i,CompactSpace (G i)]
variable [MeasurableSpace (Joint G)] [BorelSpace (Joint G)]

instance clockGroup_locallyCompact (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) :
    LocallyCompactSpace (clockSubgroup d U) := by
  letI : ∀ i,LocallyCompactSpace (G i) := fun _=>inferInstance
  have hC : IsClosed (clockSubgroup d U : Set (Joint G)) :=
    Subgroup.isClosed_topologicalClosure _
  exact hC.locallyCompactSpace

abbrev rightClockHaar (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) :
    Measure (clockSubgroup d U) := (haar (G:=clockSubgroup d U)).inv

theorem normalized_clockHaar_probability
    (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i)
    (p : ∀ i,A i→ℝ) (hp : ∀ i j,0≤p i j) (hs : ∀ i,∑ j,p i j=1)
    (R : I→ℝ) (hUpper : ∀ i j,d i j≤R i) {ε : ℝ} (hε : 0<ε)
    (hLower : ∀ i j,ε≤d i j) :
    IsProbabilityMeasure (normalizedLaw ((rightClockHaar d U).withDensity
      (jointDensity p d (subgroupDelay d U)))) := by
  have hM := clockSubgroup_density_finite_positive d U (rightClockHaar d U)
    p hp hs R hUpper hε hLower
  exact normalizedLaw_probability hM.1 hM.2

#print axioms normalized_clockHaar_probability
end ConditionalPowers.ClockCanonicalHaar
