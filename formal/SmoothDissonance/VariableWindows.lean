import SmoothDissonance.GeometricSeries
import SmoothDissonance.Reconstruction
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The admissible window lengths may change completely between bands.
The output measure and its telescoping low passes are fixed. -/

open Filter Topology MeasureTheory Finset
namespace SmoothDissonance.Reconstruction

theorem envelopes (F E : ℕ → ℝ) (J : ℕ → Finset ℕ) (L : ℕ → ℕ)
    {C r : ℝ} (k : ℕ) (hC : 0 ≤ C) (hr : 0 ≤ r) (hr' : r < 1)
    (hE : ∀ n, 0 ≤ E n)
    (henv : ∀ n : ℕ, E n ≤ C * ((n : ℝ)+1)^k * r^n)
    (hband : ∀ᶠ n in atTop, F n ≤ ∑ j ∈ J n, E (L n+j)) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 ≤ D ∧
      ∀ᶠ n in atTop, F n ≤ D * Real.exp (-δ * L n) := by
  obtain ⟨δ,hδ,_,hs,D,hD,ht⟩ := GeometricSeries.supercritical k hC hr hr' hE henv
  refine ⟨δ,D,hδ,hD,?_⟩
  filter_upwards [hband] with n hn
  have hsum := hs.comp_injective (show Function.Injective (fun j => L n + j)
    from add_right_injective _)
  exact hn.trans ((hsum.sum_le_tsum _ (fun j _ => hE _)).trans (ht _))

theorem summable_windows (L : ℕ → ℕ) {F : ℕ → ℝ} {δ D : ℝ}
    (hD : 0 ≤ D) (hF : ∀ n, 0 ≤ F n)
    (hdec : ∀ᶠ n in atTop, F n ≤ D * Real.exp (-δ * L n))
    (hL : ∀ᶠ n : ℕ in atTop, 2 * Real.log n ≤ δ * L n) : Summable F := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((hdec.and hL).and (eventually_gt_atTop 0))
  have hsum : Summable (fun n : ℕ => D * ((n:ℝ) ^ (-2:ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ) < -1)).mul_left D
  apply (summable_nat_add_iff k).mp
  refine Summable.of_nonneg_of_le (fun n => hF (n+k)) (fun n => ?_)
    ((summable_nat_add_iff k).mpr hsum)
  obtain ⟨⟨hn,hl⟩,hnk⟩ := hk (n+k) (Nat.le_add_left k n)
  have hp : (0:ℝ) < ↑(n+k) := by exact_mod_cast hnk
  apply hn.trans
  apply mul_le_mul_of_nonneg_left _ hD
  rw [Real.rpow_def_of_pos hp, Real.exp_le_exp]
  linarith

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable {μ ν : Measure X} [IsFiniteMeasure μ] [μ.WeaklyRegular]

/-- The direct variable-window criterion, before using the deterministic
concatenation result. Each tested partial sum must refer to the same μ. -/
theorem variable_windows (f : ℕ → X → ℝ) (hf : ∀ n, Integrable (f n) ν)
    (hweak : ∀ φ : X → ℝ, Continuous φ → (∀ x, ‖φ x‖ ≤ 1) →
      Tendsto (fun n => ∑ i ∈ range n, ∫ x, φ x * f i x ∂ν)
        atTop (𝓝 (∫ x, φ x ∂μ)))
    (E : ℕ → ℝ) (J : ℕ → Finset ℕ) (L : ℕ → ℕ)
    {C r : ℝ} (k : ℕ) (hC : 0 ≤ C) (hr : 0 ≤ r) (hr' : r < 1)
    (hE : ∀ n, 0 ≤ E n) (henv : ∀ n : ℕ, E n ≤ C * ((n : ℝ)+1)^k * r^n)
    (hband : ∀ᶠ n in atTop, (∫ x, ‖f n x‖ ∂ν) ≤ ∑ j ∈ J n, E (L n+j))
    (hL : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, 2 * Real.log n ≤ δ * L n) :
    μ ≪ ν := by
  obtain ⟨δ,D,hδ,hD,hb⟩ :=
    envelopes (fun n => ∫ x, ‖f n x‖ ∂ν) E J L k hC hr hr' hE henv hband
  apply absolutelyContinuous f hf _ hweak
  exact summable_windows L hD (fun n => integral_nonneg fun _ => norm_nonneg _)
    hb (hL δ hδ)

end SmoothDissonance.Reconstruction
