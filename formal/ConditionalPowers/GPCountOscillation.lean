import ConditionalPowers.GPCountRecovery
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! A quantitative lower bound for the upper limit of local counts.
First keep the open set fixed. -/

noncomputable section
set_option maxHeartbeats 930000
namespace ConditionalPowers.GPCountOscillation

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw

open GPBranchCount GPCountBudget GPCountTransport GPCountRecovery
open GPRecurrentDensity GPRotationRecurrence ProbabilityTheory

def peak (v : Circle) := limsup (tailLength v) atTop
def high (v : Circle) (y : ℝ) (U : Set ℂ) :=
  limsup (fun n => localBudget v U n y) atTop

theorem peak_le (v : Circle) : peak v ≤ 25 :=
  (limsup_le_of_le) (Eventually.of_forall fun n => N_length (v * spin n))

theorem peak_pos {v : Circle} (freq : frequent v) : 0 < peak v := by
  obtain ⟨δ,pos,h⟩ := freq
  refine pos.trans_le (le_limsup_of_frequently_le (h.mono fun n hn => ?_))
  have c := SharpLocalClock.carried (v * spin n)
  exact length_lower hn _ c.1.measurableSet (ae_iff.mp c.2)

theorem extract {v : Circle} (pos : 0 < peak v) :
    ∃ i : ℕ → ℕ, Tendsto i atTop atTop ∧
      Tendsto (tailLength v ∘ i) atTop (𝓝 (peak v)) := by
  obtain ⟨a,_,below,lim⟩ := exists_seq_strictMono_tendsto' pos
  have h (n : ℕ) : ∃ k ≥ n, a n < tailLength v k :=
    frequently_atTop.mp ((frequently_lt_of_lt_limsup) (below n).2) n
  choose i ge lt using h
  have hi : Tendsto i atTop atTop := tendsto_atTop_mono ge tendsto_id
  refine ⟨i,hi,tendsto_of_le_liminf_of_limsup_le ?_ ?_⟩
  · exact lim.liminf_eq.ge.trans (liminf_le_liminf (Eventually.of_forall fun n => (lt n).le))
  exact limsup_le_limsup_of_le (u := tailLength v) hi

theorem disintegrate {v : Circle} (ac : sigma v ≪ volume) {U : Set ℂ} (mu : MeasurableSet U)
    {A : Set ℝ} (ma : MeasurableSet A) :
    ∫⁻ y in A, (sigma v).rnDeriv volume y * κ v y U =
      (tiny.natural.restrict U).map (project v) A := by
  have hm := Kernel.measurable_coe (κ v) mu
  rw [ConditionalKernel.map_restrict_eq_withDensity_condDistrib tiny.natural
    (continuous_project v).measurable mu,withDensity_apply _ ma]
  calc
    _ = ∫⁻ y in A, κ v y U ∂volume.withDensity ((sigma v).rnDeriv volume) :=
      (setLIntegral_withDensity_eq_setLIntegral_mul volume
        (Measure.measurable_rnDeriv _ _) hm ma).symm
    _ = _ := by rw [Measure.withDensity_rnDeriv_eq _ _ ac]; rfl

/-- Along any sequence of scales whose tail lengths tend to L, the
upper envelope of every suffix dominates L times the projected density
of the restricted source. -/
theorem fixed_open {v : Circle} (ac : sigma v ≪ volume) {i : ℕ → ℕ}
    (hi : Tendsto i atTop atTop) {L : ℝ≥0∞} (ht : Tendsto (tailLength v ∘ i) atTop (𝓝 L))
    {U : Set ℂ} (op : IsOpen U) :
    ∀ᵐ y ∂volume, L * ((sigma v).rnDeriv volume y * κ v y U) ≤ high v y U := by
  let M (k : ℕ) (y : ℝ) := ⨆ n ≥ k, localBudget v U n y
  have m := (Measure.measurable_rnDeriv (sigma v) volume).mul
    (Kernel.measurable_coe (κ v) op.measurableSet)
  have bound (k : ℕ) : ∀ᵐ y ∂volume,
      L * ((sigma v).rnDeriv volume y * κ v y U) ≤ M k y := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_const.mul m)
      (fun A ma _ => ?_)
    rw [lintegral_const_mul L m,disintegrate ac op.measurableSet ma]
    refine (lower_integral ac hi ht op ma).trans (liminf_le_of_frequently_le ?_)
    apply Eventually.frequently
    filter_upwards [hi.eventually (eventually_ge_atTop k)] with j hj
    exact lintegral_mono fun y => (part_le v U (i j) y).trans
      (le_iSup₂_of_le (i j) hj le_rfl)
  filter_upwards [ae_all_iff.mpr bound] with y hy
  rw [high,limsup_eq_iInf_iSup_of_nat]
  exact le_iInf hy

end ConditionalPowers.GPCountOscillation
