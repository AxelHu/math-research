import ConformalFibres.Coding
import Mathlib.MeasureTheory.Measure.Support

/-! The support equality for a disintegration. Only the disintegration
identity on open sets and measurability of their evaluations are used. -/

noncomputable section

namespace ConformalFibres

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]

/-- An exact disintegration identity restricted to open sets of the source. -/
structure OpenPosterior (σ : Measure X) (F : X → Y) (κ : Y → Measure X) : Prop where
  measurable : ∀ U : Set X, IsOpen U → Measurable (fun y => κ y U)
  restrict_map : ∀ U : Set X, IsOpen U →
    (σ.restrict U).map F = (σ.map F).withDensity (fun y => κ y U)

/-- The density of an image restricted to a source open set is positive
exactly on its regular geometric image, up to null sets. -/
theorem ae_pos_of_reference {m ν : Measure Y} {T : Set Y} {g : Y → ℝ≥0∞}
    (hac : ν ≪ m) (hT : MeasurableSet T) (hg : Measurable g)
    (h₁ : ν.withDensity g ≪ m.restrict T)
    (h₂ : m.restrict T ≪ ν.withDensity g) :
    ∀ᵐ y ∂ν, 0 < g y ↔ y ∈ T := by
  have hzero : ∀ᵐ y ∂ν, y ∈ Tᶜ → g y = 0 := by
    rw [← setLIntegral_eq_zero_iff hT.compl hg, ← withDensity_apply g hT.compl]
    apply h₁
    rw [Measure.restrict_apply hT.compl, compl_inter_self, measure_empty]
  have hs : MeasurableSet {y | g y = 0} := hg (measurableSet_singleton 0)
  have hnull : ν.withDensity g {y | g y = 0} = 0 := by
    rw [withDensity_apply g hs, setLIntegral_eq_zero_iff hs hg]
    exact Eventually.of_forall fun _ hy => hy
  have hnone := h₂ hnull
  rw [Measure.restrict_apply hs] at hnone
  filter_upwards [hzero, measure_eq_zero_iff_ae_notMem.mp (hac hnone)] with y hz hn
  constructor
  · intro h
    by_contra hT'
    exact h.ne' (hz hT')
  · exact fun hy => pos_iff_ne_zero.mpr fun hgy => hn ⟨hgy, hy⟩

variable {Ω : Type*} [MeasurableSpace Ω] [OpensMeasurableSpace X] [MetricSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] [HasBesicovitchCovering Y]
  {P : Measure Ω} {π : Ω → X} {F : X → Y} {R : Set X} {m : Measure Y}
  [IsLocallyFiniteMeasure m] {κ : Y → Measure X}

/-- Positivity is tested on actual points of the geometric fibre in the
regular region, even if the coding has arbitrarily many overlapping cells. -/
theorem open_pos_iff (d : RegularCoding P π F R m)
    (hκ : OpenPosterior (P.map π) F κ) {U : Set X} (hU : IsOpen U) :
    ∀ᵐ y ∂(P.map π).map F, 0 < κ y U ↔ (U ∩ (R ∩ F ⁻¹' {y})).Nonempty := by
  have h₁ := d.open_push_ac hU
  have h₂ := d.open_push_reverse_ac hU
  rw [hκ.restrict_map U hU] at h₁ h₂
  filter_upwards [ae_pos_of_reference d.output_ac (d.open_image_measurable hU)
    (hκ.measurable U hU) h₁ h₂] with y hy
  rw [hy]
  constructor
  · rintro ⟨x, ⟨hx, hr⟩, h⟩
    exact ⟨x, hx, hr, h⟩
  · rintro ⟨x, hx, hr, h⟩
    exact ⟨x, ⟨hx, hr⟩, h⟩

variable [SecondCountableTopology X]

/-- The support is the closure taken after intersecting with the fibre.
The exceptional set is independent of the source open set. -/
theorem ae_conditional_support (d : RegularCoding P π F R m)
    (hκ : OpenPosterior (P.map π) F κ) :
    ∀ᵐ y ∂(P.map π).map F, (κ y).support = closure (R ∩ F ⁻¹' {y}) := by
  have hall : ∀ᵐ y ∂(P.map π).map F, ∀ U ∈ countableBasis X,
      0 < κ y U ↔ (U ∩ (R ∩ F ⁻¹' {y})).Nonempty := by
    apply (ae_ball_iff (countable_countableBasis X)).mpr
    exact fun _ hu => open_pos_iff d hκ (isOpen_of_mem_countableBasis hu)
  filter_upwards [hall] with y hy
  ext x
  have hb := isBasis_countableBasis X
  rw [hb.nhds_hasBasis.mem_measureSupport, hb.mem_closure_iff]
  exact ⟨fun h U hU hx => (hy U hU).mp (h U ⟨hU, hx⟩),
    fun h U hU => (hy U hU.1).mpr (h U hU.1 hU.2)⟩

/-- Everywhere regular case of the preceding equality. -/
theorem ae_conditional_support_full (d : RegularCoding P π F univ m)
    (hκ : OpenPosterior (P.map π) F κ) (hF : Continuous F) :
    ∀ᵐ y ∂(P.map π).map F, (κ y).support = F ⁻¹' {y} := by
  filter_upwards [ae_conditional_support d hκ] with y hy
  rw [hy, univ_inter, (isClosed_singleton.preimage hF).closure_eq]

end ConformalFibres
