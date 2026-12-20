import ConditionalPowers.GPConditionalSupport

/-! At a typical observed value the fibre has the same dimension
in every open set which meets it. No exceptional addresses are
discarded at a value shared by several projected cylinders. -/

noncomputable section
set_option maxHeartbeats 930000
namespace ConditionalPowers.GPLocalSlices

open Set Function Filter Metric MeasureTheory GaussianPins
open scoped ENNReal
open GPWords GPMassEstimate GPScalarSlices OriginalSharpGP OriginalGPDarkLaw
open GPConditionalSupport GPExceptionalDirections GPLengthEquivalence FibreMeasure

theorem local_dim {v : Circle} {y : ℝ} (ed : exactSlice v y) (support : (κ v y).support = slice v y)
    (U : Set ℂ) (openU : IsOpen U) (meet : (slice v y ∩ U).Nonempty) :
    dimH (slice v y ∩ U) = ENNReal.ofReal (exponent-1) := by
  refine le_antisymm ((dimH_mono inter_subset_left).trans_eq ed.2) ?_
  obtain ⟨x,hx,hu⟩ := meet
  have pos : 0 < κ v y U :=
    (Measure.mem_support_iff_forall x).mp (support.symm ▸ hx) _ (openU.mem_nhds hu)
  have mass : ∀ᵐ z ∂κ v y, z ∈ slice v y := by
    rw [← support]
    exact Measure.support_mem_ae
  have lower : κ v y U ≤ κ v y (slice v y ∩ U) :=
    measure_mono_ae (mass.mono fun _ hz h => ⟨hz,h⟩)
  exact mass_lower _ ed.1 (pos.trans_le lower).ne'

/-- Geometric homogeneity of the slice on every relatively open piece,
for Lebesgue-almost every observed value in the entire image. -/
theorem almost_everywhere :
    ∀ᵐ θ : ℝ,
      let v := Circle.exp θ
      (sigma v ≪ volume.restrict (N v)) ∧ (volume.restrict (N v) ≪ sigma v) ∧
      0 < volume (N v) ∧
      ∀ᵐ y ∂volume.restrict (N v), exactSlice v y ∧ allBranches v y ∧
        (κ v y).support = slice v y ∧
        ∀ U : Set ℂ, IsOpen U → (slice v y ∩ U).Nonempty →
          dimH (slice v y ∩ U) = ENNReal.ofReal (exponent-1) := by
  filter_upwards [directions,all_tails] with θ h ht
  refine ⟨h.2.1,h.2.2.1,h.1,?_⟩
  have carried := (inside (Circle.exp θ)).filter_mono h.2.2.1.ae_le
  filter_upwards [h.2.2.2,ae_restrict_of_ae (allBranches_ae ht),carried] with y ed all sub
  have support := Set.Subset.antisymm sub (covers all)
  exact ⟨ed,all,support,local_dim ed support⟩

end ConditionalPowers.GPLocalSlices
