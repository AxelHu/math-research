import ConditionalPowers.GPSharpness
import ConditionalPowers.OriginalPlaneSetPassage
import ConditionalPowers.SharpCubeDensity

/-! From orthogonal coordinates back to the original observation
πᵥ(z) = Re(vz). The geometric fibres attain the conditional dimension
almost everywhere for the scalar pushforward itself. -/

noncomputable section
set_option maxHeartbeats 1200000
namespace ConditionalPowers.GPScalarSlices

open Set Function Filter Topology MeasureTheory ProbabilityTheory GaussianPins
open scoped ENNReal InnerProductSpace
open OriginalSharpGP OriginalGPDarkLaw OriginalGPRotations
open FibreMeasure OriginalPlaneSetPassage

theorem coordinate {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [mY : MeasurableSpace Y] [bY : BorelSpace Y]
    (Q : ℂ →L[ℝ] Y) (L : Y ≃L[ℝ] ℝ)
    (law : GoodFor tiny.natural (exponent-1) Q) :
    GoodFor tiny.natural (exponent-1) (L.toContinuousLinearMap.comp Q) := by
  let u : Y ≃ᵐ ℝ := L.toHomeomorph.toMeasurableEquiv
  constructor
  · have ha : (tiny.natural.map Q).map u ≪ volume :=
      (law.1.map u.measurable).trans
        (SharpCubeDensity.onto (volume : Measure Y) L.toContinuousLinearMap L.surjective)
    rw [Measure.map_map u.measurable Q.continuous.measurable] at ha
    exact ha
  exact OriginalConditionalCoordinate.property tiny.natural id measurable_id
    Q Q.continuous.measurable u (fun η => exactLocal η (exponent-1)) law.2

/-- An actual relabeling of the observed value, including its
conditional source law. -/
theorem relabel (v : Circle) (good : Good tiny.natural (exponent-1) (P v).kerᗮ) :
    GoodFor tiny.natural (exponent-1) (P v) := by
  let K := (P v).kerᗮ
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  obtain ⟨L,eq⟩ := OriginalOrthogonalReadout.factor (P v) (onto v)
  rw [eq]
  exact coordinate (Y:=K) (mY:=borel K) (bY:=⟨rfl⟩) K.orthogonalProjection L good

theorem carried : ∀ᵐ z ∂tiny.natural, z ∈ tiny.attractor := by
  refine (ae_map_iff tiny.code_continuous.measurable.aemeasurable tiny.compact.measurableSet).mpr ?_
  exact ae_of_all _ fun x => mem_range_self x

theorem size : dimH tiny.attractor = ENNReal.ofReal exponent :=
  (OriginalSharpCarrier.dimensions _ _ carried
    (zero_le_one.trans OriginalGPDarkLaw.big.le) OriginalGPDarkLaw.bounds).2

def slice (v : Circle) (y : ℝ) := tiny.attractor ∩ project v ⁻¹' {y}

theorem sets (v : Circle) (good : GoodFor tiny.natural (exponent-1) (P v)) :
    0 < volume (N v) ∧
    essSup (fun y => dimH (slice v y)) volume = ENNReal.ofReal (exponent-1) := by
  have labels : ∀ _ : ℕ, GoodFor tiny.natural (exponent-(1 : ℕ)) (P v) := by
    intro _
    simpa using good
  have h := pass_gen (k:=1) tiny.attractor (P v) (Module.finrank_self ℝ)
    (fun _ => tiny.natural) (fun _ => tiny.attractor) (fun _ => tiny.compact)
    (fun _ => Subset.rfl) (fun _ => carried) exponent size
    (fun _ => exponent) tendsto_const_nhds labels
  rw [Nat.cast_one] at h
  exact h

theorem slices (v : Circle) (good : GoodFor tiny.natural (exponent-1) (P v)) :
    ∀ᵐ y ∂sigma v,
      exactLocal (condDistrib id (project v) tiny.natural y) (exponent-1) ∧
      dimH (slice v y) = ENNReal.ofReal (exponent-1) := by
  have car := ConditionalKernel.ae_condDistrib_of_address tiny.natural
    (continuous_project v).measurable (fun _ z => z ∈ tiny.attractor)
    (tiny.compact.measurableSet.preimage measurable_snd) carried
  have fib := ConditionalKernel.ae_condDistrib_fibre tiny.natural (continuous_project v).measurable
  have upper := ENNReal.ae_le_essSup (μ:=volume) (fun y => dimH (slice v y))
  rw [(sets v good).2] at upper
  have ac : sigma v ≪ volume := good.1
  have ed : ∀ᵐ y ∂sigma v, exactLocal (condDistrib id (project v) tiny.natural y)
      (exponent-1) := good.2
  filter_upwards [car,fib,upper.filter_mono ac.ae_le,ed] with y hy he hu hdim
  refine ⟨hdim,le_antisymm hu (mass_lower _ hdim ?_)⟩
  have h : ∀ᵐ z ∂condDistrib id (project v) tiny.natural y, z ∈ slice v y :=
    (hy.and he).mono fun _ h => ⟨h.1,h.2⟩
  intro hz
  have one : (condDistrib id (project v) tiny.natural y) univ ≤
      (condDistrib id (project v) tiny.natural y) (slice v y) :=
    measure_mono_ae (h.mono fun _ hx _ => hx)
  simp [hz] at one

end ConditionalPowers.GPScalarSlices
