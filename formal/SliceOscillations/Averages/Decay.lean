import SliceOscillations.Averages.Regularized

/-! Fatou's lemma for the actual box averages and the consequence of
summable squared norms. Only the a.e. density identification is an input. -/
noncomputable section
set_option maxHeartbeats 340000
namespace SliceOscillations.Averages.Decay

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open AveragedEnergy Regularized Projection Centred Shells

abbrev plane : Measure (ℝ × ℝ) := angles.prod volume

def IsDensity (w : Stream → ℝ) (d : ℕ → ℝ) (g : ℝ × ℝ → ℝ) : Prop :=
  Measurable g ∧ ∀ᵐ z ∂plane, Tendsto (fun j => densityAt w (d j) z) atTop (𝓝 (g z))

theorem fatou {d : ℕ → ℝ} (hd : ∀ j, 0 < d j) (zero : Tendsto d atTop (𝓝 0))
    {w : Stream → ℝ} (m : BoundedWeight w) {g : ℝ × ℝ → ℝ} (hg : IsDensity w d g) :
    (∫⁻ z, ENNReal.ofReal (g z ^ 2) ∂plane) ≤ ENNReal.ofReal (exactEnergy w) := by
  let F (j : ℕ) (z : ℝ × ℝ) := ENNReal.ofReal (densityAt w (d j) z ^ 2)
  have a : Tendsto (fun j => ∫⁻ z, F j z ∂plane) atTop (𝓝 (ENNReal.ofReal (exactEnergy w))) := by
    have eq (j : ℕ) : (∫⁻ z, F j z ∂plane) =
        ENNReal.ofReal (∫ z, densityAt w (d j) z ^ 2 ∂plane) :=
      (ofReal_integral_eq_lintegral_ofReal (integrated m (hd j)).1
        (ae_of_all _ fun _ => sq_nonneg _)).symm
    simp_rw [eq]
    exact ENNReal.tendsto_ofReal (Regularized.limit hd zero m)
  have fm (j : ℕ) : Measurable (F j) :=
    ((measurable_density m (d j)).pow_const 2).ennreal_ofReal
  refine le_trans ?_ ((lintegral_liminf_le (μ := plane) fm).trans_eq a.liminf_eq)
  refine lintegral_mono_ae ?_
  filter_upwards [hg.2] with z hz
  exact (ENNReal.tendsto_ofReal (hz.pow 2)).liminf_eq.ge

theorem bound {d : ℕ → ℝ} (hd : ∀ j, 0 < d j) (zero : Tendsto d atTop (𝓝 0))
    {h : Stream → ℝ} (m : Mark h) (n : ℕ) {g : ℝ × ℝ → ℝ}
    (hg : IsDensity (suffix n h) d g) :
    (∫⁻ z, ENNReal.ofReal (g z ^ 2) ∂plane) ≤ ENNReal.ofReal (9 * ratio^n) :=
  (fatou hd zero (from_mark m n) hg).trans
    (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (AveragedEnergy.signed m n)))

theorem series {g : ℕ → ℝ × ℝ → ℝ} (mg : ∀ n, Measurable (g n)) {C : ℝ} (hc : 0 ≤ C)
    (estimate : ∀ n, (∫⁻ z, ENNReal.ofReal (g n z ^ 2) ∂plane) ≤
      ENNReal.ofReal (C * ratio^n)) :
    ∀ᵐ z ∂plane, Tendsto (fun n => g n z) atTop (𝓝 0) := by
  let F (n : ℕ) (z : ℝ × ℝ) := ENNReal.ofReal (g n z ^ 2)
  have fm (n : ℕ) : Measurable (F n) := ((mg n).pow_const 2).ennreal_ofReal
  have fin : (∫⁻ z, ∑' n, F n z ∂plane) ≠ ∞ := by
    rw [lintegral_tsum (fun n => (fm n).aemeasurable)]
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum
      (fun n => estimate n)) ?_)
    have pos (n : ℕ) : 0 ≤ C * ratio^n := by unfold ratio; positivity
    rw [← ENNReal.ofReal_tsum_of_nonneg pos (summable_ratios.mul_left C)]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum fm) fin] with z hz
  have a := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz.ne
  have b := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp a
  have c : Tendsto (fun n => g n z ^ 2) atTop (𝓝 0) := by
    simpa only [comp_def,F,ENNReal.toReal_ofReal (sq_nonneg (_ : ℝ)),ENNReal.toReal_zero] using b
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.norm_eq_abs] using c.sqrt

theorem pointwise {d : ℕ → ℝ} (hd : ∀ j, 0 < d j) (zero : Tendsto d atTop (𝓝 0))
    {h : Stream → ℝ} (m : Mark h) {g : ℕ → ℝ × ℝ → ℝ}
    (hg : ∀ n, IsDensity (suffix n h) d (g n)) :
    ∀ᵐ z ∂plane, Tendsto (fun n => g n z) atTop (𝓝 0) :=
  series (fun n => (hg n).1) (by norm_num : (0:ℝ) ≤ 9)
    (fun n => bound hd zero m n (hg n))

end SliceOscillations.Averages.Decay
