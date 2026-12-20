import ConditionalPowers.GPCountRate
import ConditionalPowers.GPCountBasis
import ConditionalPowers.GPCountWeak
import ConditionalPowers.GPLocalSlices

/-! Exact local rates, critical Hausdorff nullity and oscillation for
the concrete 125/169 Gaussian grid. -/

noncomputable section
set_option maxHeartbeats 930000
namespace ConditionalPowers.GPMultiplicity

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw

open GPBranchCount GPCountBudget GPCountOscillation GPCountBasis GPCountHausdorff
open GPExceptionalDirections GPRotationRecurrence

theorem all_directions (v : Circle) :
    ∀ᵐ y ∂volume, hausdorffMeasure (exponent-1) (slice v y) = 0 ∧
      ∀ U : Set ℂ, liminf (fun n => localBudget v U n y) atTop = 0 ∧
        high v y U ≤ 50 * (sigma v).rnDeriv volume y ∧
        50 * (sigma v).rnDeriv volume y < ∞ := by
  filter_upwards [GPCountCollapse.collapse v,GPCountUpper.upper v] with y zero h
  refine ⟨critical zero,fun U => ⟨?_,(high_mono v y (subset_univ U)).trans h.1,h.2⟩⟩
  exact le_antisymm ((liminf_le_liminf (Eventually.of_forall fun n =>
    local_le v U n y)).trans_eq zero) bot_le

theorem singular {v : Circle} (sing : sigma v ⟂ₘ volume) :
    ∀ᵐ y ∂volume, ∀ U : Set ℂ, Tendsto (fun n => localBudget v U n y) atTop (𝓝 0) := by
  have zero := Measure.rnDeriv_eq_zero_of_mutuallySingular sing
    (Measure.AbsolutelyContinuous.rfl (μ := volume))
  filter_upwards [all_directions v,zero] with y h hy U
  have b := (h.2 U).2.1
  change (sigma v).rnDeriv volume y = 0 at hy
  rw [hy,mul_zero] at b
  exact tendsto_of_le_liminf_of_limsup_le bot_le b

/-- The peak tail length dominates the initial length at typical
angles. Recurrence is applied to a countable collection of closed sets. -/
theorem recurrent_length :
    ∀ᵐ θ : ℝ, volume (N (Circle.exp θ)) ≤ peak (Circle.exp θ) := by
  let E (q : ℚ) := {v | volume (N v) < (q : ℝ).toNNReal}ᶜ
  have back := ae_all_iff.mpr fun q =>
    returns (E q) (GPExceptionalTopology.thin_open (q : ℝ).toNNReal).isClosed_compl
  filter_upwards [back] with θ h
  by_contra! lt
  obtain ⟨q,_,a,b⟩ := ENNReal.lt_iff_exists_rat_btwn.mp lt
  have mem : Circle.exp θ ∈ E q := not_lt.mpr b.le
  exact a.not_ge (le_limsup_of_frequently_le ((h q mem).mono fun _ hn => not_lt.mp hn))

/-- One exceptional set of observed values is removed. All nonempty
relatively open pieces have the asserted log rate and oscillation. -/
theorem typical :
    ∀ᵐ θ : ℝ,
      let v := Circle.exp θ
      0 < volume (N v) ∧ volume (N v) ≤ peak v ∧ peak v ≤ 25 ∧
      ∀ᵐ y ∂volume.restrict (N v), exactSlice v y ∧ (κ v y).support = slice v y ∧
        hausdorffMeasure (exponent-1) (slice v y) = 0 ∧
        ∀ U : Set ℂ, IsOpen U → (slice v y ∩ U).Nonempty →
          dimH (slice v y ∩ U) = ENNReal.ofReal (exponent-1) ∧
          Tendsto (fun n : ℕ => Real.log (count v y U n) / n) atTop
            (𝓝 (Real.log (169/125))) ∧
          liminf (fun n => localBudget v U n y) atTop = 0 ∧
          0 < peak v * (sigma v).rnDeriv volume y * κ v y U ∧
          peak v * (sigma v).rnDeriv volume y * κ v y U ≤ high v y U ∧
          high v y U ≤ 50 * (sigma v).rnDeriv volume y ∧
          50 * (sigma v).rnDeriv volume y < ∞ := by
  filter_upwards [GPLocalSlices.almost_everywhere,recurrent_length] with θ h back
  let v := Circle.exp θ
  have pos : 0 < peak v := h.2.2.1.trans_le back
  have ac : sigma v ≪ volume := h.1.trans Measure.absolutelyContinuous_restrict
  refine ⟨h.2.2.1,back,peak_le v,?_⟩
  have dense := (Measure.rnDeriv_pos ac).filter_mono h.2.1.ae_le
  filter_upwards [h.2.2.2,dense,ae_restrict_of_ae (all_open ac pos),
    ae_restrict_of_ae (all_directions v)] with y sy density lower all
  refine ⟨sy.1,sy.2.2.1,all.1,?_⟩
  intro U op meet
  have dim := sy.2.2.2 U op meet
  obtain ⟨zero,upper,fin⟩ := all.2 U
  have rate := GPCountRate.growth dim (upper.trans_lt fin)
  obtain ⟨x,hx,hu⟩ := meet
  have mass : 0 < κ v y U :=
    (Measure.mem_support_iff_forall x).mp (sy.2.2.1.symm ▸ hx) _ (op.mem_nhds hu)
  exact ⟨dim,rate,zero,pos_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero pos.ne' density.ne')
    mass.ne'),lower U op,upper,fin⟩

end ConditionalPowers.GPMultiplicity
