import ConditionalPowers.GPCountBudget

/-! Every fixed direction encounters arbitrarily short tail projections.
Fatou's lemma makes the normalized cost vanish along a subsequence. -/

noncomputable section
set_option maxHeartbeats 930000
namespace ConditionalPowers.GPCountCollapse

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw

open GPBranchCount GPCountBudget GPExceptionalTopology

theorem short (v : Circle) {δ : ℝ≥0∞} (pos : 0 < δ) :
    ∃ᶠ n in atTop, tailLength v n < δ := by
  obtain ⟨w,hw⟩ := GPSharpness.residual.1.nonempty
  have nonempty : {a | volume (N a) < δ}.Nonempty :=
    ⟨w,(GPSharpness.zero hw).trans_lt pos⟩
  apply frequently_atTop.mpr
  intro l
  have dense := (mul_left_surjective (v * spin l)).denseRange.comp
    (tiny.rotation_dense tiny_residue) (continuous_const.mul continuous_id)
  obtain ⟨_,⟨j,rfl⟩,small⟩ := Dense.exists_mem_open dense (thin_open δ) nonempty
  refine ⟨l+j,Nat.le_add_right _ _,?_⟩
  rw [tailLength,spin_add,← mul_assoc]
  exact small

theorem lower_limit (v : Circle) : liminf (tailLength v) atTop = 0 := by
  exact le_antisymm ((liminf_le_iff).mpr fun _ h => short v h) bot_le

/-- No absolute continuity assumption. The exceptional set of scalar
values may depend on the direction. -/
theorem collapse (v : Circle) :
    ∀ᵐ y ∂volume, liminf (fun n => budget v n y) atTop = 0 := by
  have m := GPCountBudget.measurable v
  have h := lintegral_liminf_le (μ := volume) m
  simp_rw [first_moment,lower_limit] at h
  exact (lintegral_eq_zero_iff (Measurable.liminf m)).mp (le_antisymm h bot_le)

theorem scaled {a : ℕ → ℝ≥0∞} (zero : liminf a atTop = 0) (c : ℝ) :
    liminf (fun n => ENNReal.ofReal c * a n) atTop = 0 := by
  have h := ENNReal.liminf_mul_le (f := atTop) (u := fun _ : ℕ => ENNReal.ofReal c) (v := a)
    (Or.inr (zero.trans_ne ENNReal.zero_ne_top)) (Or.inl (by simp))
  rw [zero,mul_zero] at h
  exact le_antisymm h bot_le

end ConditionalPowers.GPCountCollapse
