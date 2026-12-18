import ConditionalPowers.BandLimit
import ConditionalPowers.ConditionalTail

/-! Turn summed dyadic-band control into the weighted L¹ tail
required by the conditional local-dimension argument. -/
namespace ConditionalPowers.WeightedBandTail

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

variable {Y : Type*} [MeasurableSpace Y]

/-- A telescoping sequence of smoothing approximations has L¹ error
bounded by the sum of the L¹ sizes of the remaining bands. -/
theorem lintegral_tail_of_smoothing (base : Measure Y) (g : Y → ℝ)
    (A : ℕ → Y → ℝ) (hA : ∀ j, AEMeasurable (A j) base)
    (hConv : ∀ᵐ y ∂base, Tendsto (fun j => A j y) atTop (𝓝 (g y))) (N : ℕ) :
    (∫⁻ y, ‖g y-A N y‖ₑ ∂base) ≤
      ∑' j : ℕ, (∫⁻ y, ‖A (j+N+1) y-A (j+N) y‖ₑ ∂base) := by
  have he (j : ℕ) : AEMeasurable (fun y => ‖A (j+N+1) y-A (j+N) y‖ₑ) base :=
    ((hA _).sub (hA _)).enorm
  rw [←lintegral_tsum he]
  apply lintegral_mono_ae
  filter_upwards [hConv] with y hy
  have hLim : Tendsto (fun j : ℕ => ‖A (j+N) y-A N y‖ₑ) atTop (𝓝 (‖g y-A N y‖ₑ)) :=
    continuous_enorm.continuousAt.tendsto.comp ((hy.comp (tendsto_add_atTop_nat N)).sub_const _)
  apply le_of_tendsto hLim
  apply Filter.Eventually.of_forall
  intro j
  have hTel : (∑ i ∈ Finset.range j, (A (i+N+1) y-A (i+N) y)) = A (j+N) y-A N y := by
    simpa only [Nat.succ_add, Nat.zero_add] using Finset.sum_range_sub (fun i => A (i+N) y) j
  rw [←hTel]
  exact (enorm_sum_le _ _).trans (ENNReal.sum_le_tsum _)

private theorem interchange {ι : Type*} (C : Finset ι) (B : ι → ℕ → ℝ≥0∞) :
    ∑ i ∈ C, ∑' j, B i j = ∑' j, ∑ i ∈ C, B i j := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | insert i C hi ih =>
    simp only [Finset.sum_insert hi,ih, ENNReal.tsum_add]

/-- Geometric control of aggregate bands above each cutoff supplies
the weighted approximation error across all the conditional scales.
The bound is on the whole sum at a fixed frequency, not on the
number of stopped cylinders. -/
theorem weighted_smoothing_errors_ne_top (base : Measure Y)
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (g : ∀ n, ι n → Y → ℝ)
    (A : ∀ n, ι n → ℕ → Y → ℝ) (p : ∀ n, ι n → ℝ≥0)
    (N : ℕ → ℕ) (hN : ∀ n, n ≤ N n)
    (hA : ∀ n i j, AEMeasurable (A n i j) base)
    (hConv : ∀ n i, ∀ᵐ y ∂base, Tendsto (fun j => A n i j y) atTop (𝓝 (g n i y)))
    {K q : ℝ≥0∞} (hK : K ≠ ∞) (hq : q < 1)
    (hBands : ∀ n j, N n ≤ j →
      (∑ i : ι n, 2*(p n i:ℝ≥0∞)*(∫⁻ y, ‖A n i (j+1) y-A n i j y‖ₑ ∂base)) ≤ K*q^j) :
    (∑' n, ∑ i : ι n, 2*(p n i:ℝ≥0∞)*(∫⁻ y, ‖g n i y-A n i (N n) y‖ₑ ∂base)) ≠ ∞ := by
  apply ConditionalPowers.ConditionalTail.geometric_weighted_tail hK hq N hN
  intro n
  let B (i : ι n) (j : ℕ) :=
    2*(p n i:ℝ≥0∞)*(∫⁻ y, ‖A n i (j+N n+1) y-A n i (j+N n) y‖ₑ ∂base)
  calc
    _ ≤ ∑ i : ι n, ∑' j, B i j := by
      apply Finset.sum_le_sum
      intro i _
      simp only [B,ENNReal.tsum_mul_left]
      exact mul_le_mul_right (lintegral_tail_of_smoothing base _ _ (hA n i) (hConv n i) (N n)) _
    _ = ∑' j, ∑ i : ι n, B i j := interchange _ B
    _ ≤ _ := by
      apply ENNReal.tsum_le_tsum
      intro j
      simpa only [B,Nat.add_comm j (N n)] using hBands n (j+N n) (Nat.le_add_left _ _)

end ConditionalPowers.WeightedBandTail
