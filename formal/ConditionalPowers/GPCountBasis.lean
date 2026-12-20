import ConditionalPowers.GPCountOscillation

/-! Remove the exceptional scalar set before choosing the open set.
Finite unions of countably many basis elements suffice by regularity. -/

noncomputable section
set_option maxHeartbeats 930000
namespace ConditionalPowers.GPCountBasis

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw

open GPBranchCount GPCountBudget GPCountOscillation TopologicalSpace

abbrev Basic := ↥(countableBasis ℂ)

def patch (F : Finset Basic) : Set ℂ := ⋃ V ∈ F, V.val

theorem patch_open (F : Finset Basic) : IsOpen (patch F) :=
  isOpen_iUnion fun V => isOpen_iUnion fun _ => (isBasis_countableBasis ℂ).isOpen V.property

theorem enclose {U K : Set ℂ} (op : IsOpen U) (sub : K ⊆ U) (cp : IsCompact K) :
    ∃ F : Finset Basic, K ⊆ patch F ∧ patch F ⊆ U := by
  classical
  let B : Set Basic := {V | V.val ⊆ U}
  have cov : K ⊆ ⋃ V ∈ B, V.val := by
    intro z hz
    obtain ⟨V,hv,mem,h⟩ := (isBasis_countableBasis ℂ).mem_nhds_iff.mp (op.mem_nhds (sub hz))
    exact mem_iUnion.mpr ⟨⟨V,hv⟩,mem_iUnion.mpr ⟨h,mem⟩⟩
  obtain ⟨D,hD,finite,hcov⟩ := cp.elim_finite_subcover_image
    (fun V (_ : V ∈ B) => (isBasis_countableBasis ℂ).isOpen V.property) cov
  refine ⟨finite.toFinset,?_,?_⟩
  · simpa only [patch,Set.Finite.mem_toFinset] using hcov
  exact iUnion₂_subset fun V hv => hD (finite.mem_toFinset.mp hv)

theorem high_mono (v : Circle) (y : ℝ) {U V : Set ℂ} (sub : U ⊆ V) :
    high v y U ≤ high v y V := by
  refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
  have c : count v y U n ≤ count v y V n := by
    apply Finset.card_le_card
    intro w hw
    obtain ⟨z,⟨hz,hu⟩,hc⟩ := mem_hit.mp hw
    exact mem_hit.mpr ⟨z,⟨hz,sub hu⟩,hc⟩
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr c) (zero_le (weight n))

/-- One scalar exceptional set works simultaneously for every open
piece. Its individual conditional probability appears in the bound. -/
theorem all_open {v : Circle} (ac : sigma v ≪ volume) (pos : 0 < peak v) :
    ∀ᵐ y ∂volume, ∀ U : Set ℂ, IsOpen U →
      peak v * (sigma v).rnDeriv volume y * κ v y U ≤ high v y U := by
  obtain ⟨i,hi,ht⟩ := extract pos
  have p := ae_all_iff.mpr fun F => fixed_open ac hi ht (patch_open F)
  filter_upwards [p] with y hy U op
  rw [op.measure_eq_iSup_isCompact (κ v y)]
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun K => iSup_le fun sub => iSup_le fun cp => ?_
  obtain ⟨F,a,b⟩ := enclose op sub cp
  have h := hy F
  rw [← mul_assoc] at h
  refine le_trans ?_ (h.trans (high_mono v y b))
  gcongr

end ConditionalPowers.GPCountBasis
